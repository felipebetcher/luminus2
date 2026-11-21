//! A computation as coroutines on a frame stack: the measure of what a
//! call costs where each function of evaluation is a coroutine and each
//! call of one pushes the callee's state on a byte stack
//! (`scratchpad/pausable-measure/`).
//!
//! Each thread has one frame stack, of a fixed size, so a frame never
//! moves while it runs. A frame is a coroutine's state, then a header
//! that says how to resume it and its size. A call (`call!`) pushes the
//! callee; by `DIRECT`, the caller then either resumes it at once by a
//! static call, and yields only where the callee yields, or yields at
//! once, and the driver (`drive`) resumes the frame on top. A frame that
//! ends leaves its result in the stack's slot, and the frame below reads
//! it there. `run` is the plain function around: it pushes a coroutine
//! and drives it to its end.
//!
//! Nothing here waits for an answer: a stop is a result (`Wrong::Stopped`)
//! that each frame ends with, as a plain function returns it, so what a
//! computation gives and the replay of `waiting.rs` are as before.
//!
//! Time: per call, a push of the callee's state, a resume and a pop; by
//! the driver, two indirect calls more. Space: the frames on the path.

#![allow(unsafe_code)]

use std::cell::UnsafeCell;
use std::marker::PhantomData;
use std::mem::{MaybeUninit, size_of};
use std::ops::{Coroutine, CoroutineState};
use std::pin::Pin;

use crate::waiting::Work;

/// Whether a call resumes the callee at once (`true`), or yields to the
/// driver, which resumes it (`false`).
pub(crate) const DIRECT: bool = match option_env!("LUMINUS_PAUSABLE_DRIVER") {
    Some(_) => false,
    None => true,
};

/// Whether a call resumed at once runs the callee where the caller
/// made it, on the native stack, in a slot reserved on the frame stack,
/// and copies it there only where it yields (`true`); or pushes it first
/// and resumes it on the frame stack (`false`).
pub(crate) const IN_PLACE: bool = match option_env!("LUMINUS_PAUSABLE_PUSH") {
    Some(_) => false,
    None => true,
};

/// How many frames may be resumed at once, nested on the native stack,
/// before a call yields to the driver.
pub(crate) const DEPTH: u32 = 48;

/// The bytes of a thread's frame stack: a bound, past which a push
/// panics.
const CAPACITY: usize = 64 << 20;

const ALIGN: usize = 16;

/// What a frame says to whoever resumed it.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Signal {
    /// A frame was pushed above: resume the top.
    Pushed,
}

/// The resume argument: the work of the computation, and the frame
/// stack it runs on.
#[derive(Clone, Copy)]
pub(crate) struct Resume(*mut Work<'static>, *mut FrameStack);

impl Resume {
    /// The work. Each use takes it anew and holds it across no yield.
    #[inline(always)]
    #[allow(clippy::mut_from_ref)]
    pub(crate) fn work(self) -> &'static mut Work<'static> {
        // SAFETY: the work outlives the run that resumes, and no other
        // reference to it is used while this one is.
        unsafe { &mut *self.0 }
    }

    #[inline(always)]
    pub(crate) fn frames(self) -> *mut FrameStack {
        self.1
    }
}

/// After the state of each frame.
#[repr(C, align(16))]
#[derive(Clone, Copy)]
struct Header {
    resume: unsafe fn(*mut u8, Resume) -> bool,
    size: usize,
}

/// A thread's frames.
pub(crate) struct FrameStack {
    base: *mut u8,
    top: usize,
    /// Where an ended frame leaves its result.
    slot: [MaybeUninit<u64>; 8],
    /// Frames resumed at once, nested on the native stack.
    pub(crate) direct: u32,
}

std::thread_local! {
    static FRAMES: UnsafeCell<FrameStack> = UnsafeCell::new(FrameStack::new());
}

impl FrameStack {
    fn new() -> FrameStack {
        let layout = std::alloc::Layout::from_size_align(CAPACITY, ALIGN).expect("a layout");
        // SAFETY: the layout is not empty.
        let base = unsafe { std::alloc::alloc(layout) };
        assert!(!base.is_null(), "the frame stack is allocated");
        FrameStack {
            base,
            top: 0,
            slot: [MaybeUninit::uninit(); 8],
            direct: 0,
        }
    }

    /// Pushes `coroutine`: where its state is, and a marker of its
    /// result's type.
    #[inline(always)]
    pub(crate) unsafe fn push<C>(&mut self, coroutine: C) -> (*mut C, PhantomData<C::Return>)
    where
        C: Coroutine<Resume, Yield = Signal>,
    {
        const { assert!(std::mem::align_of::<C>() <= ALIGN) };
        let size = (size_of::<C>() + ALIGN - 1) & !(ALIGN - 1);
        let needed = size + size_of::<Header>();
        assert!(self.top + needed <= CAPACITY, "the frame stack is full");
        // SAFETY: in bounds, aligned, and above every frame in use.
        unsafe {
            let at = self.base.add(self.top).cast::<C>();
            at.write(coroutine);
            self.base
                .add(self.top + size)
                .cast::<Header>()
                .write(Header {
                    resume: resume_frame::<C>,
                    size,
                });
            self.top += needed;
            (at, PhantomData)
        }
    }

    /// Reserves a frame for a coroutine of type `C`, with its header, and
    /// gives where its state goes.
    #[inline(always)]
    pub(crate) unsafe fn reserve<C>(&mut self) -> *mut C
    where
        C: Coroutine<Resume, Yield = Signal>,
    {
        const { assert!(std::mem::align_of::<C>() <= ALIGN) };
        let size = (size_of::<C>() + ALIGN - 1) & !(ALIGN - 1);
        let needed = size + size_of::<Header>();
        assert!(self.top + needed <= CAPACITY, "the frame stack is full");
        // SAFETY: in bounds, aligned, and above every frame in use.
        unsafe {
            let at = self.base.add(self.top).cast::<C>();
            self.base
                .add(self.top + size)
                .cast::<Header>()
                .write(Header {
                    resume: resume_frame::<C>,
                    size,
                });
            self.top += needed;
            at
        }
    }

    #[inline(always)]
    unsafe fn header(&self) -> Header {
        // SAFETY: a frame is on the stack.
        unsafe {
            *self
                .base
                .add(self.top - size_of::<Header>())
                .cast::<Header>()
        }
    }

    /// Pops the frame on top, whose state was moved out or ended.
    #[inline(always)]
    pub(crate) unsafe fn pop(&mut self) {
        // SAFETY: a frame is on the stack.
        let header = unsafe { self.header() };
        self.top -= header.size + size_of::<Header>();
    }

    #[inline(always)]
    unsafe fn put<T>(&mut self, value: T) {
        const { assert!(size_of::<T>() <= 64 && std::mem::align_of::<T>() <= 8) };
        // SAFETY: the slot holds 64 bytes aligned to 8.
        unsafe { self.slot.as_mut_ptr().cast::<T>().write(value) }
    }

    /// The result the frame above left.
    #[inline(always)]
    pub(crate) unsafe fn take<T>(&mut self, _: PhantomData<T>) -> T {
        // SAFETY: the frame of this type wrote it.
        unsafe { self.slot.as_ptr().cast::<T>().read() }
    }
}

/// Resumes the frame at `state`, of type `C`; where it ends, its result
/// goes to the slot and its frame is dropped: `true`.
unsafe fn resume_frame<C>(state: *mut u8, resume: Resume) -> bool
where
    C: Coroutine<Resume, Yield = Signal>,
{
    // SAFETY: `state` is a frame of type `C`, which does not move.
    let coroutine = unsafe { Pin::new_unchecked(&mut *state.cast::<C>()) };
    match coroutine.resume(resume) {
        CoroutineState::Yielded(Signal::Pushed) => false,
        CoroutineState::Complete(value) => {
            // SAFETY: an ended coroutine holds nothing to drop.
            unsafe { (*resume.frames()).put(value) };
            true
        }
    }
}

/// Resumes the frame on top until the one at `floor` ends.
unsafe fn drive(resume: Resume, floor: usize) {
    let frames = resume.frames();
    loop {
        // SAFETY: frames are on the stack above `floor`.
        unsafe {
            let header = (*frames).header();
            let state = (*frames)
                .base
                .add((*frames).top - size_of::<Header>() - header.size);
            if (header.resume)(state, resume) {
                (*frames).pop();
                if (*frames).top == floor {
                    return;
                }
            }
        }
    }
}

/// What `coroutine` gives, run on this thread's frame stack with `work`.
pub(crate) fn run<C>(work: &mut Work<'_>, coroutine: C) -> C::Return
where
    C: Coroutine<Resume, Yield = Signal>,
{
    let resume = Resume(
        std::ptr::from_mut(work).cast::<Work<'static>>(),
        FRAMES.with(UnsafeCell::get),
    );
    let frames = resume.frames();
    // SAFETY: the frames pushed here are driven off before it returns, and
    // nothing above `floor` is in use by a frame below.
    unsafe {
        let floor = (*frames).top;
        let direct = (*frames).direct;
        (*frames).direct = 0;
        let (_, marker) = (*frames).push(coroutine);
        drive(resume, floor);
        (*frames).direct = direct;
        (*frames).take(marker)
    }
}

/// What a call of a coroutine came to: its result, where it ended at
/// once, or the marker of its result, where it yielded and its frame
/// waits on the stack.
pub(crate) enum Entered<T> {
    Ended(T),
    Waits(PhantomData<T>),
}

/// The call of `coroutine`: pushed, then resumed at once where `DIRECT`
/// lets it, and popped where it ended.
#[inline(always)]
pub(crate) fn enter<C>(resume: Resume, mut coroutine: C) -> Entered<C::Return>
where
    C: Coroutine<Resume, Yield = Signal>,
{
    let frames = resume.frames();
    // SAFETY: the frame pushed is above every frame in use, and does not
    // move until it is popped.
    unsafe {
        if IN_PLACE && DIRECT && (*frames).direct < DEPTH {
            let at = (*frames).reserve::<C>();
            (*frames).direct += 1;
            // A coroutine that is not `static` holds no borrow of itself,
            // so it moves to its frame after it yields.
            let state = Pin::new_unchecked(&mut coroutine).resume(resume);
            (*frames).direct -= 1;
            return match state {
                CoroutineState::Complete(value) => {
                    (*frames).pop();
                    Entered::Ended(value)
                }
                CoroutineState::Yielded(Signal::Pushed) => {
                    at.write(coroutine);
                    Entered::Waits(PhantomData)
                }
            };
        }
        let (at, marker) = (*frames).push(coroutine);
        if !DIRECT || (*frames).direct >= DEPTH {
            return Entered::Waits(marker);
        }
        (*frames).direct += 1;
        let state = Pin::new_unchecked(&mut *at).resume(resume);
        (*frames).direct -= 1;
        match state {
            CoroutineState::Complete(value) => {
                (*frames).pop();
                Entered::Ended(value)
            }
            CoroutineState::Yielded(Signal::Pushed) => Entered::Waits(marker),
        }
    }
}

/// The result a callee that waited left, once the driver ran it to its
/// end.
#[inline(always)]
pub(crate) fn taken<T>(resume: Resume, marker: PhantomData<T>) -> T {
    // SAFETY: the callee of this marker's type ended and wrote it.
    unsafe { (*resume.frames()).take(marker) }
}

/// `CALL.await` in a coroutine whose resume argument is `RESUME`: the
/// callee pushed, and run to its end, the caller yielding while it does.
macro_rules! call {
    ($resume:ident, $call:expr) => {{
        match $crate::pausable::enter($resume, $call) {
            $crate::pausable::Entered::Ended(value) => value,
            $crate::pausable::Entered::Waits(marker) => {
                $resume = yield $crate::pausable::Signal::Pushed;
                $crate::pausable::taken($resume, marker)
            }
        }
    }};
}

pub(crate) use call;

/// A slice handed to a callee as a pointer: a coroutine's argument
/// cannot borrow its caller's state, which is a frame it yields from.
#[derive(Clone, Copy)]
pub(crate) struct Slice<T>(*const T, usize);

impl<T> Slice<T> {
    pub(crate) fn of(slice: &[T]) -> Slice<T> {
        Slice(slice.as_ptr(), slice.len())
    }

    /// The slice; its owner is a caller waiting for this callee.
    #[allow(clippy::needless_lifetimes)]
    pub(crate) fn read<'a>(self) -> &'a [T] {
        // SAFETY: the caller that owns the slice waits until the callee
        // ends, and changes nothing meanwhile.
        unsafe { std::slice::from_raw_parts(self.0, self.1) }
    }
}

/// A computation of evaluation as a coroutine of the frame stack: it
/// gives what the plain function gives.
pub(crate) trait Pausable<T>:
    Coroutine<Resume, Yield = Signal, Return = Result<T, crate::world::Wrong>>
{
}

impl<T, C> Pausable<T> for C where
    C: Coroutine<Resume, Yield = Signal, Return = Result<T, crate::world::Wrong>>
{
}

/// Resumes a callee nested in its caller's state.
#[allow(dead_code)]
#[inline(always)]
pub(crate) fn resume_nested<C>(child: &mut C, resume: Resume) -> CoroutineState<Signal, C::Return>
where
    C: Coroutine<Resume, Yield = Signal>,
{
    // SAFETY: a coroutine that is not `static` holds no borrow of itself.
    unsafe { Pin::new_unchecked(child) }.resume(resume)
}

/// `CALL.await` nested: the callee's state is a local of the caller's,
/// and what it yields the caller yields.
#[allow(unused_macros)]
macro_rules! nest {
    ($resume:ident, $call:expr) => {{
        let mut child = $call;
        loop {
            match $crate::pausable::resume_nested(&mut child, $resume) {
                ::std::ops::CoroutineState::Yielded(signal) => $resume = yield signal,
                ::std::ops::CoroutineState::Complete(value) => break value,
            }
        }
    }};
}

#[allow(unused_imports)]
pub(crate) use nest;
