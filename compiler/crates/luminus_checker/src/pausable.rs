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
    /// The value stack: lists the frames hold by `Values`, last in first
    /// out, each at a multiple of 16 bytes.
    values: *mut u8,
    values_top: usize,
    /// The lowest address of this thread's native stack, with the margin
    /// a frame resumed in place may use below it.
    native_floor: usize,
    /// The question a frame waits for, where a run may wait: the driver
    /// stops and gives it to the rule (`drive_until`).
    asked: Option<crate::waiting::Wanted>,
    /// Whether the run in work may wait: one a rule drives itself, with
    /// no plain code between it and its frames.
    pub(crate) may_wait: bool,
}

/// The native stack a callee resumed in place may use, at most, before
/// the next check: past it, the callee waits for the driver.
const NATIVE_MARGIN: usize = 128 << 10;

/// The lowest address of this thread's stack: macOS says where its stack
/// starts and its size.
#[cfg(target_os = "macos")]
fn native_bottom() -> usize {
    unsafe extern "C" {
        fn pthread_self() -> usize;
        fn pthread_get_stackaddr_np(thread: usize) -> usize;
        fn pthread_get_stacksize_np(thread: usize) -> usize;
    }
    // SAFETY: plain reads of this thread's attributes.
    unsafe {
        let thread = pthread_self();
        pthread_get_stackaddr_np(thread) - pthread_get_stacksize_np(thread)
    }
}

#[cfg(not(target_os = "macos"))]
fn native_bottom() -> usize {
    0
}

/// The address of a local of the caller, which is where its stack is.
#[inline(always)]
fn here() -> usize {
    let marker = 0_u8;
    std::hint::black_box(&raw const marker) as usize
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
        // SAFETY: the layout is not empty.
        let values = unsafe { std::alloc::alloc(layout) };
        assert!(!values.is_null(), "the value stack is allocated");
        FrameStack {
            base,
            top: 0,
            slot: [MaybeUninit::uninit(); 8],
            direct: 0,
            values,
            values_top: 0,
            native_floor: native_bottom() + NATIVE_MARGIN,
            asked: None,
            may_wait: false,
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
#[allow(dead_code)]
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
        if IN_PLACE && DIRECT && (*frames).direct < DEPTH && here() > (*frames).native_floor {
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
        if !DIRECT || (*frames).direct >= DEPTH || here() <= (*frames).native_floor {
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
#[allow(unused_macros)]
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

#[allow(unused_imports)]
pub(crate) use call;

/// A slice handed to a callee as a pointer: a coroutine's argument
/// cannot borrow its caller's state, which is a frame it yields from.
#[derive(Clone, Copy)]
#[allow(dead_code)]
pub(crate) struct Slice<T>(*const T, usize);

#[allow(dead_code)]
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
#[allow(dead_code)]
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

/// How a call in start form went (`begin`): it ended in its plain part
/// before it reached a call that may wait, or ended in place after it, or
/// its frame waits on the stack, its result to come in the slot.
pub(crate) enum Start<T> {
    Done(T),
    Waits(PhantomData<T>),
}

/// The rest of a call from the first call it reached that may wait: the
/// coroutine `rest`, run at once in place; its frame is reserved, and
/// written only where it yields.
#[allow(dead_code)]
#[inline(always)]
pub(crate) fn begin<C>(resume: Resume, rest: C) -> Start<C::Return>
where
    C: Coroutine<Resume, Yield = Signal>,
{
    match enter(resume, rest) {
        Entered::Ended(value) => Start::Done(value),
        Entered::Waits(marker) => Start::Waits(marker),
    }
}

/// What a call in start form gives, run from plain code on this
/// thread's frame stack with `work`.
#[allow(dead_code)]
pub(crate) fn run_start<T>(work: &mut Work<'_>, start: impl FnOnce(Resume) -> Start<T>) -> T {
    let resume = Resume(
        std::ptr::from_mut(work).cast::<Work<'static>>(),
        FRAMES.with(UnsafeCell::get),
    );
    let frames = resume.frames();
    // SAFETY: as in `run`.
    unsafe {
        let floor = (*frames).top;
        let values_floor = (*frames).values_top;
        let direct = (*frames).direct;
        let may_wait = (*frames).may_wait;
        (*frames).direct = 0;
        (*frames).may_wait = false;
        let started = start(resume);
        let value = match started {
            Start::Done(value) => value,
            Start::Waits(marker) => {
                drive(resume, floor);
                (*frames).take(marker)
            }
        };
        (*frames).direct = direct;
        (*frames).may_wait = may_wait;
        (*frames).values_top = values_floor;
        value
    }
}

/// `START.await` in a coroutine, `START` a call in start form.
#[allow(unused_macros)]
macro_rules! wait {
    ($resume:ident, $start:expr) => {{
        match $start {
            $crate::pausable::Start::Done(value) => value,
            $crate::pausable::Start::Waits(marker) => {
                $resume = yield $crate::pausable::Signal::Pushed;
                $crate::pausable::taken($resume, marker)
            }
        }
    }};
}

#[allow(unused_imports)]
pub(crate) use wait;

/// `RESULT?` in the plain part of a call in start form.
#[allow(unused_macros)]
macro_rules! done_try {
    ($result:expr) => {
        match $result {
            Ok(value) => value,
            Err(wrong) => return $crate::pausable::Start::Done(Err(wrong)),
        }
    };
}

#[allow(unused_imports)]
pub(crate) use done_try;

/// `RESULT?` inside a level merged into its caller: the error ends the
/// block `LABEL`, so that what follows the level still runs.
#[allow(unused_macros)]
macro_rules! tri {
    ($label:lifetime, $result:expr) => {
        match $result {
            Ok(value) => value,
            Err(wrong) => break $label Err(wrong),
        }
    };
}

#[allow(unused_imports)]
pub(crate) use tri;

/// A list of `T` on the value stack: where it starts, and how many. A
/// frame holds this in place of a borrow, so it stays `Copy`, and stays
/// right where the stacks are copied whole.
pub(crate) struct Values<T> {
    at: u32,
    len: u32,
    of: PhantomData<T>,
}

impl<T> Clone for Values<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Values<T> {}

#[allow(dead_code)]
impl<T> Values<T> {
    /// The list from its item `start` on.
    pub(crate) fn from(self, start: usize) -> Values<T> {
        let start = start.min(self.len as usize);
        Values {
            at: self.at + (start * size_of::<T>()) as u32,
            len: self.len - start as u32,
            of: PhantomData,
        }
    }

    pub(crate) fn len(self) -> usize {
        self.len as usize
    }
}

/// A list of `len` values, written later by `set`, on top of the value
/// stack.
#[allow(dead_code)]
pub(crate) fn alloc<T: Copy>(resume: Resume, len: usize) -> Values<T> {
    const { assert!(std::mem::align_of::<T>() <= ALIGN) };
    let frames = resume.frames();
    // SAFETY: the value stack is this thread's, and nothing above its top
    // is in use.
    unsafe {
        let at = (*frames).values_top;
        let bytes = (len * size_of::<T>() + ALIGN - 1) & !(ALIGN - 1);
        assert!(at + bytes <= CAPACITY, "the value stack is full");
        (*frames).values_top = at + bytes;
        Values {
            at: at as u32,
            len: len as u32,
            of: PhantomData,
        }
    }
}

/// `items`, copied on top of the value stack.
#[allow(dead_code)]
pub(crate) fn push<T: Copy>(resume: Resume, items: &[T]) -> Values<T> {
    let values = alloc::<T>(resume, items.len());
    // SAFETY: `alloc` gave room for them.
    unsafe {
        std::ptr::copy_nonoverlapping(
            items.as_ptr(),
            (*resume.frames())
                .values
                .add(values.at as usize)
                .cast::<T>(),
            items.len(),
        );
    }
    values
}

/// `items`, moved on top of the value stack.
#[allow(dead_code, clippy::needless_pass_by_value)]
pub(crate) fn push_vec<T: Copy>(resume: Resume, items: Vec<T>) -> Values<T> {
    push(resume, &items)
}

/// Item `index` of `values` set to `value`.
#[allow(dead_code)]
pub(crate) fn set<T: Copy>(resume: Resume, values: Values<T>, index: usize, value: T) {
    assert!(index < values.len as usize);
    // SAFETY: in the list.
    unsafe {
        (*resume.frames())
            .values
            .add(values.at as usize)
            .cast::<T>()
            .add(index)
            .write(value);
    }
}

/// The items of `values`: read where they are needed, held across no
/// yield.
#[allow(dead_code, clippy::needless_lifetimes)]
pub(crate) fn read<'a, T: Copy>(resume: Resume, values: Values<T>) -> &'a [T] {
    // SAFETY: the list is below the top of the value stack, written, and
    // the stack does not move.
    unsafe {
        std::slice::from_raw_parts(
            (*resume.frames())
                .values
                .add(values.at as usize)
                .cast::<T>(),
            values.len as usize,
        )
    }
}

/// `values` with `item` after its last: in place where it is on top of
/// the value stack, and otherwise copied there first.
#[allow(dead_code)]
pub(crate) fn grow<T: Copy>(resume: Resume, values: Values<T>, item: T) -> Values<T> {
    let frames = resume.frames();
    // SAFETY: as in `alloc`.
    unsafe {
        let end = values.at as usize
            + ((values.len as usize * size_of::<T>() + ALIGN - 1) & !(ALIGN - 1));
        let values = if end == (*frames).values_top {
            values
        } else {
            push(resume, read(resume, values))
        };
        (*frames).values_top = values.at as usize;
        let grown = alloc::<T>(resume, values.len as usize + 1);
        set(resume, grown, values.len as usize, item);
        grown
    }
}

/// The value stack back to where `values` starts: it and every list
/// above it are freed.
#[allow(dead_code)]
pub(crate) fn free<T>(resume: Resume, values: Values<T>) {
    // SAFETY: the lists above are those of calls that ended.
    unsafe { (*resume.frames()).values_top = values.at as usize };
}

/// `begin`, where the coroutine is `Copy`: the compiler's proof that a
/// frame holds no borrow and no owner.
#[allow(dead_code)]
#[inline(always)]
pub(crate) fn begin_copy<C>(resume: Resume, rest: C) -> Start<C::Return>
where
    C: Coroutine<Resume, Yield = Signal> + Copy,
{
    begin(resume, rest)
}

/// `begin_copy` of the coroutine `make` makes, made and run in a frame of
/// its own: its state takes native stack only where it runs, not in the
/// frame of every caller that could make it.
#[allow(dead_code)]
#[inline(never)]
pub(crate) fn begin_made<C>(resume: Resume, make: impl FnOnce() -> C) -> Start<C::Return>
where
    C: Coroutine<Resume, Yield = Signal> + Copy,
{
    begin(resume, make())
}

/// The frame running waits for the answer of `wanted`: the driver stops
/// at the next frame it would resume, and gives the question to the rule.
#[allow(dead_code)]
pub(crate) fn ask(resume: Resume, wanted: crate::waiting::Wanted) {
    // SAFETY: the frame stack is this thread's.
    unsafe { (*resume.frames()).asked = Some(wanted) };
}

/// Whether the run in work may wait for an answer.
#[allow(dead_code)]
pub(crate) fn may_wait(resume: Resume) -> bool {
    // SAFETY: the frame stack is this thread's.
    unsafe { (*resume.frames()).may_wait }
}

/// The frames and the lists of a run that waits, as bytes, and where they
/// stood: what a rule keeps while it asks.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Paused {
    frames: luminus_structures::Array<u8>,
    values: luminus_structures::Array<u8>,
    floor: usize,
    values_floor: usize,
}

/// What a run a rule drives came to: its result, or the question it waits
/// for and what it keeps meanwhile.
pub(crate) enum Driven<T> {
    Done(T),
    Waits(crate::waiting::Wanted, Paused, PhantomData<T>),
}

/// The run of `start`, or of the frames `paused` kept, on this thread's
/// stacks, driven until its root ends or a frame asks.
#[allow(dead_code)]
pub(crate) fn drive_waiting<T>(
    work: &mut Work<'_>,
    kept: &luminus_structures::Kept,
    paused: Option<(Paused, PhantomData<T>)>,
    start: &mut impl FnMut(Resume) -> Start<T>,
) -> Driven<T> {
    let resume = Resume(
        std::ptr::from_mut(work).cast::<Work<'static>>(),
        FRAMES.with(UnsafeCell::get),
    );
    let frames = resume.frames();
    // SAFETY: the run is this thread's, from `floor` up, and nothing above
    // is in use; frames hold no address of the stacks, so they are taken
    // up where they stood.
    unsafe {
        let floor = (*frames).top;
        let values_floor = (*frames).values_top;
        let direct = (*frames).direct;
        let may_wait = (*frames).may_wait;
        (*frames).direct = 0;
        (*frames).may_wait = true;
        let marker = match paused {
            Some((paused, marker)) => {
                assert!(
                    paused.floor == floor && paused.values_floor == values_floor,
                    "frames taken up where they stood"
                );
                let counted = TRIALS.then(luminus_structures::thread_counts);
                let bytes = paused.frames.read(kept);
                std::ptr::copy_nonoverlapping(
                    bytes.as_ptr(),
                    (*frames).base.add(floor),
                    bytes.len(),
                );
                (*frames).top = floor + bytes.len();
                let bytes = paused.values.read(kept);
                std::ptr::copy_nonoverlapping(
                    bytes.as_ptr(),
                    (*frames).values.add(values_floor),
                    bytes.len(),
                );
                (*frames).values_top = values_floor + bytes.len();
                if let Some(before) = counted {
                    let after = luminus_structures::thread_counts();
                    copied(
                        1,
                        (*frames).top - floor + (*frames).values_top - values_floor,
                        after.0 - before.0,
                    );
                }
                Some(marker)
            }
            None => match start(resume) {
                Start::Done(value) => {
                    (*frames).direct = direct;
                    (*frames).may_wait = may_wait;
                    return Driven::Done(value);
                }
                Start::Waits(marker) => Some(marker),
            },
        };
        let marker = marker.expect("a run that waits has a root");
        let driven = match drive_until(resume, floor) {
            None => Driven::Done((*frames).take(marker)),
            Some(wanted) => {
                let frame_bytes =
                    std::slice::from_raw_parts((*frames).base.add(floor), (*frames).top - floor);
                let value_bytes = std::slice::from_raw_parts(
                    (*frames).values.add(values_floor),
                    (*frames).values_top - values_floor,
                );
                let counted = TRIALS.then(luminus_structures::thread_counts);
                let paused = Paused {
                    frames: luminus_structures::Array::of_slice(frame_bytes, kept),
                    values: luminus_structures::Array::of_slice(value_bytes, kept),
                    floor,
                    values_floor,
                };
                if let Some(before) = counted {
                    let after = luminus_structures::thread_counts();
                    copied(0, frame_bytes.len() + value_bytes.len(), after.0 - before.0);
                }
                Driven::Waits(wanted, paused, marker)
            }
        };
        (*frames).top = floor;
        (*frames).values_top = values_floor;
        (*frames).direct = direct;
        (*frames).may_wait = may_wait;
        driven
    }
}

/// `drive`, which stops where a frame asks: the question.
unsafe fn drive_until(resume: Resume, floor: usize) -> Option<crate::waiting::Wanted> {
    let frames = resume.frames();
    loop {
        // SAFETY: frames are on the stack above `floor`.
        unsafe {
            if let Some(wanted) = (*frames).asked.take() {
                return Some(wanted);
            }
            let header = (*frames).header();
            let state = (*frames)
                .base
                .add((*frames).top - size_of::<Header>() - header.size);
            if (header.resume)(state, resume) {
                (*frames).pop();
                if (*frames).top == floor {
                    return None;
                }
            }
        }
    }
}

/// Whether the measure counts what saving and taking up paused stacks
/// cost, and `waited` takes each pause up twice, as a trial would
/// (`LUMINUS_TRIALS` set at compile time).
pub(crate) const TRIALS: bool = option_env!("LUMINUS_TRIALS").is_some();

/// The sizes the copies are counted by: at most 256 bytes, 1 KiB, 4 KiB,
/// 16 KiB, 64 KiB, and more.
const COPY_SIZES: [usize; 5] = [256, 1 << 10, 4 << 10, 16 << 10, 64 << 10];

std::thread_local! {
    /// For saves (0) and take-ups (1), by size: copies, bytes and
    /// instructions, the counts' own cost in them.
    static COPIES: std::cell::Cell<[[[u64; 3]; 6]; 2]> = const { std::cell::Cell::new([[[0; 3]; 6]; 2]) };
}

fn copied(kind: usize, bytes: usize, instructions: u64) {
    let size = COPY_SIZES
        .iter()
        .position(|&size| bytes <= size)
        .unwrap_or(5);
    COPIES.with(|copies| {
        let mut all = copies.get();
        let row = &mut all[kind][size];
        row[0] += 1;
        row[1] += bytes as u64;
        row[2] += instructions;
        copies.set(all);
    });
}

/// The copies counted on this thread since the last call, written for the
/// measure: `kind:size:copies:bytes:instructions` for each counted.
pub(crate) fn copies_taken() -> String {
    let all = COPIES.with(|copies| copies.replace([[[0; 3]; 6]; 2]));
    let mut out = Vec::new();
    for (kind, sizes) in all.iter().enumerate() {
        for (size, row) in sizes.iter().enumerate() {
            if row[0] > 0 {
                out.push(format!("{kind}:{size}:{}:{}:{}", row[0], row[1], row[2]));
            }
        }
    }
    out.join(",")
}

#[cfg(test)]
mod copies {
    use luminus_structures::{Array, Kept};

    /// What saving paused stacks of each size into the world's store and
    /// taking them up cost, in instructions: `cargo test -p
    /// luminus_checker --lib copies -- --nocapture`.
    #[test]
    fn cost_by_size() {
        let kept = Kept::new();
        let mut stack = vec![0_u8; 4 << 20];
        for (index, byte) in stack.iter_mut().enumerate() {
            *byte = index as u8;
        }
        let pair = {
            let before = luminus_structures::thread_counts();
            let after = luminus_structures::thread_counts();
            after.0 - before.0
        };
        for size in [
            256,
            1 << 10,
            4 << 10,
            16 << 10,
            64 << 10,
            256 << 10,
            1 << 20,
        ] {
            let rounds = 64;
            let (mut saved, mut taken) = (0, 0);
            for _ in 0..rounds {
                let before = luminus_structures::thread_counts();
                let array = Array::of_slice(&stack[..size], &kept);
                let between = luminus_structures::thread_counts();
                let bytes = array.read(&kept);
                stack[size..2 * size].copy_from_slice(bytes);
                let after = luminus_structures::thread_counts();
                saved += between.0 - before.0 - pair;
                taken += after.0 - between.0 - pair;
                assert_eq!(&stack[size..2 * size], &stack[..size]);
            }
            println!(
                "copy\\t{size}\\tsave {}\\ttake up {}\\tsave per byte {:.2}\\ttake up per byte {:.3}",
                saved / rounds,
                taken / rounds,
                saved as f64 / rounds as f64 / size as f64,
                taken as f64 / rounds as f64 / size as f64
            );
        }
    }
}
