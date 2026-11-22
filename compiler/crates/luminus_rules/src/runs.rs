//! Computations as coroutines that wait in place: a run, its frame stack
//! and its driver.
//!
//! A function marked `#[waits]` (`luminus_rule`) gives a `Call`, a value
//! that runs nothing until it is awaited: its plain function, as a
//! function pointer, with its receiver, its arguments and its lists.
//! Awaited, the plain function begins the body as one coroutine
//! (`begin`). `begin` reserves the coroutine's frame on the frame stack
//! and runs it at once, in place, on the native stack; the coroutine is
//! written to its frame only where it yields. A coroutine yields only
//! where a call it awaits waits: so a call that ends at once costs the
//! reserve of its frame and its run in place.
//!
//! A run carries one `Copy` value of its driver's, its state: the
//! driver hands it in (`drive`), every frame reads and writes it in place
//! (`Run::state`), and it is saved with the run where it waits. It is
//! apart from the stacks, in a thread-local of its own, and a run nested
//! in another has its own.
//!
//! A run waits on a request of the engine (`requests.rs`): awaited in a
//! run, a request that hands the engine a verb pushes a frame that holds
//! it, and every frame under it yields, up to the driver. The driver
//! gives the verb to whoever drives the run (`drive`), and the
//! run is saved as the bytes of its frames (`Paused`). Taken up with the
//! reply (`take_up`), the bytes are written back on the stacks
//! and the frame on top reads the reply. A paused run is a pair of
//! handles into a `Kept`, so copying it is O(1), and each copy is taken
//! up on its own: that is what a trial needs.
//!
//! The frame stack is a growable array of bytes. A frame is the bytes of
//! a coroutine, then a header: how to resume it, its size, where the
//! value stack stood when its call began, and its serial number. Its
//! room is reserved where its call begins, and its bytes and header are
//! written only where it yields (`seal`): a frame that ends in place is
//! never written, and takes no serial. The driver resumes the frame on
//! top by reading it out to the native
//! stack, resuming it there, and writing it back where it yields. A
//! frame that ends leaves its result in the result slot, marked with its
//! serial, and the frame under it reads it there (`taken`).
//!
//! Each thread has its stacks and its state (`THREAD`), and a run is
//! driven on those of the thread that drives it. The driver reads their
//! address once, and every call of the run is handed it in its `Run`, so
//! no operation of a call looks the thread-local up. A coroutine is
//! resumed with the `Run` of the thread that resumes it, and the macro
//! writes it to the coroutine's `run` at each `.await` (`run = yield`):
//! the `run` from before the yield is then not live across it, and rustc
//! keeps no local in a frame that is not. A frame that keeps a `Run`
//! across a yield anyway, as a copy in a local or in a value, is refused
//! (`HoldsNoRun`). So a frame holds no address of the stacks or of
//! another frame, offsets count from the floor of the run, and a paused
//! run is taken up at any height of the stacks of any thread (`Paused`
//! is `Send` where its state is).
//!
//! What the types force:
//!
//! - A frame is `Frame`: it is `Copy`, so it holds no owner, and its
//!   bytes may be copied, moved and written twice.
//! - A frame lives for `'frame`, the lifetime of its call (`Run<'run,
//!   'frame>`): it keeps what outlives the run, its own lists and the lists
//!   its caller gave it, and no borrow of a local of its call or of its
//!   caller, whose frame may end, or be saved and taken up elsewhere,
//!   while it waits.
//! - A list (`Values`, `runs/lists.rs`) is freed when the call that made
//!   it ends, and cannot be returned or stored past it. So is a value the
//!   run owns (`Owned`, `runs/owned.rs`): what a frame keeps across an
//!   `.await` that is not `Copy`, of which the frame holds the handle.
//!
//! The safety of the module stands on these facts:
//!
//! - Every coroutine written to a frame is `Copy` and `Unpin`. So its
//!   bytes are a whole value wherever they are copied, and a copy left
//!   behind is never dropped: nothing in it needs a drop.
//! - Every frame read out of the stack is read as the type its header
//!   was written for: the header and the bytes are written together, by
//!   the function monomorphized for that type (`seal`, `resume_frame`).
//! - No reference into the stacks is held across a resume, which may
//!   push frames and grow them; frames are found by offsets, read again
//!   after each resume.
//! - A result is read as its type only where the slot holds the result
//!   of the frame the reader's `Waiting` names, by serial; serials are
//!   never reused on a thread's stacks, and a run taken up moves the
//!   counter past every serial it holds.
//! - A borrow of a thread's stacks lasts one operation that runs no
//!   frame (`stacks`), so two are never alive at once.
//! - Every `Run` holds the address of the stacks of the thread it is
//!   used on: the driver makes it there, a call hands it on, a resume
//!   hands it anew, no frame or request keeps one across a yield
//!   (`HoldsNoRun`), and a `Run` crosses no thread (it is neither `Send`
//!   nor `Sync`).
//! - A paused run is taken up only within `'run`, which outlives every
//!   borrow its frames hold.
//!
//! Time: per call, a reserve of its frame, its run in place, and a write
//! of it where it yields. Per resume by the driver, a read and a write of the frame.
//! Pausing and taking up copy the bytes of the run's frames and lists,
//! and move or clone the values it owns. Space: the frames, lists and
//! owned values of the calls in progress; a paused run, its bytes and
//! its owned values.

#![allow(unsafe_code)]

use std::any::TypeId;
use std::cell::UnsafeCell;
use std::marker::PhantomData;
use std::mem::{MaybeUninit, align_of, size_of};
use std::ops::{Coroutine, CoroutineState};
use std::pin::Pin;
use std::ptr::NonNull;

use luminus_structures::{Array, Kept};

use crate::verbs::{Reply, Verb};

mod lists;
mod owned;

pub use lists::{HoldsNoValues, Items, Values};
use lists::{SavedStack, ValueStack};
pub use owned::Owned;

/// How many frames may run in place, nested on the native stack, before
/// a call waits for the driver: where frames run, never what they give.
const DEPTH: u32 = 48;

/// What a frame yields: a frame was pushed above it, which runs first.
#[derive(Clone, Copy, Debug)]
pub struct Pushed;

/// A coroutine that may be kept in a frame: `Copy`, so it holds no owner
/// (a `Vec`, a `Box`), and `HoldsNoRun`, so it keeps no `Run` across a
/// yield. A list kept across an `.await` is a `Values`, on the run's
/// value stack.
pub trait Frame: Copy + HoldsNoRun {}

impl<T: Copy + HoldsNoRun> Frame for T {}

/// What holds no `Run`: a frame, across each yield, and a request. A run
/// that waits may be taken up on another thread, and a `Run` holds the
/// address of the stacks of the thread it was handed on: so a frame
/// keeps none, and each `.await` hands the coroutine's `run` anew.
#[diagnostic::on_unimplemented(
    message = "a `Run` is not kept across an `.await`: `{Self}` holds one",
    label = "a run may go on on another thread after the `.await`",
    note = "each `.await` hands `run` anew: name `run` after it, and keep no copy of it, in a local or in a value, from before it"
)]
pub auto trait HoldsNoRun {}

impl !HoldsNoRun for Run<'_, '_> {}

/// What a `Kept` boxes is a `dyn Any`, which is `'static`, and no `Run`
/// is: its `'frame` is the call's own. So a `Kept` holds none, though its
/// boxes hide their types.
impl HoldsNoRun for Kept {}

/// What a call holds of its run, passed to every call by the macro
/// (`run`): the address of the stacks and the state of the thread it
/// works on. It is handed anew at each resume, and no frame keeps one
/// across a yield (`HoldsNoRun`), so every `Run` reaches the stacks of
/// the thread that resumed the frame. It is neither `Send` nor `Sync`.
///
/// `'run` is the lifetime of the run, the same for every call of it, and
/// `'frame` the call's own, shorter (`'run: 'frame`, which rustc infers
/// from the fields). The plain function of a call is a function for every
/// `'frame`, so inside it `'frame` is a lifetime of its own: what outlives
/// it is what outlives `'run` and the lists of the call (`Values`, and
/// those it was given, `Entry`), and no local of the call. Both are
/// invariant, so no call can shorten or lengthen them.
#[derive(Clone, Copy)]
pub struct Run<'run, 'frame> {
    /// This thread's stacks and state.
    thread: NonNull<Thread>,
    run: PhantomData<fn(&'run ()) -> &'run ()>,
    frame: PhantomData<fn(&'frame ()) -> &'frame ()>,
    /// What gives `'run: 'frame`.
    within: PhantomData<&'frame &'run ()>,
}

impl Run<'_, '_> {
    #[inline]
    pub(crate) fn new(thread: NonNull<Thread>) -> Self {
        Run {
            thread,
            run: PhantomData,
            frame: PhantomData,
            within: PhantomData,
        }
    }

    /// `change` given the state of the run, which it reads and writes in
    /// place: the one `Copy` value of type `S` the run was driven with
    /// (`drive`), saved with the run where it waits.
    ///
    /// # Panics
    ///
    /// Where the run's state is not an `S`, or where `change` reaches the
    /// state again: through `state`, or by driving a run.
    #[inline]
    pub fn state<S: Copy + 'static, R>(self, change: impl FnOnce(&mut S) -> R) -> R {
        let place = state_of(self.thread);
        // SAFETY: the state is reached only through its place, and no
        // reference into it is alive but the one lent here (`lent`).
        unsafe {
            assert!(
                (*place).of == Some(TypeId::of::<S>()) && !(*place).lent,
                "the state of a run is read as its type, once at a time"
            );
            (*place).lent = true;
            let lent = Lent(place);
            let result = change(&mut *(&raw mut (*place).bytes).cast::<S>());
            drop(lent);
            result
        }
    }
}

impl Run<'_, '_> {
    /// The stacks of the thread the run is on. A borrow made of them
    /// lasts one operation that runs no frame, so no two are alive at
    /// once: frames are found by offsets, read again after each resume.
    #[inline]
    pub(crate) fn stacks(self) -> NonNull<RunStacks> {
        stacks_of(self.thread)
    }

    /// Where the stacks stand, from the floor of the run.
    #[inline]
    fn mark(self) -> Mark {
        // SAFETY: no other borrow of the stacks is alive (`stacks`).
        let stacks = unsafe { &*self.stacks().as_ptr() };
        Mark {
            entries: stacks.values.mark(),
        }
    }
}

/// What the runs of a thread work on: its stacks, and the state of the
/// run in work. The state is apart from the stacks, so a reference into
/// it lent to a closure is not reached by a borrow of the stacks.
pub(crate) struct Thread {
    stacks: UnsafeCell<RunStacks>,
    state: UnsafeCell<State>,
}

std::thread_local! {
    /// What the runs of this thread work on. Its address is read where a
    /// run is driven, and every call of the run is handed it in its `Run`.
    static THREAD: Thread = const {
        Thread {
            stacks: UnsafeCell::new(RunStacks::new()),
            state: UnsafeCell::new(State {
                of: None,
                lent: false,
                bytes: MaybeUninit::uninit(),
            }),
        }
    };
}

/// This thread's stacks and state.
#[inline]
fn thread() -> NonNull<Thread> {
    THREAD.with(|thread| NonNull::from(thread))
}

#[inline]
fn stacks_of(thread: NonNull<Thread>) -> NonNull<RunStacks> {
    // SAFETY: the thread's stacks and state live as long as the thread,
    // and only shared references to them are made.
    NonNull::new(unsafe { thread.as_ref() }.stacks.get()).expect("the stacks of a thread")
}

#[inline]
fn state_of(thread: NonNull<Thread>) -> *mut State {
    // SAFETY: as `stacks_of`.
    unsafe { thread.as_ref() }.state.get()
}

/// The bytes a run's state may take: where it is kept, never what it is.
const STATE_BYTES: usize = 128;

/// The state of the run in work on a thread, as bytes, and its type.
#[derive(Clone, Copy)]
struct State {
    of: Option<TypeId>,
    /// Whether `Run::state` lends it to a closure.
    lent: bool,
    bytes: MaybeUninit<[u128; STATE_BYTES / 16]>,
}

impl State {
    #[inline]
    fn of<S: Copy + 'static>(state: S) -> State {
        const {
            assert!(
                size_of::<S>() <= STATE_BYTES && align_of::<S>() <= 16,
                "a run's state takes 128 bytes at most, aligned to 16 at most"
            );
        };
        let mut bytes = MaybeUninit::<[u128; STATE_BYTES / 16]>::uninit();
        // SAFETY: the bytes have room for an `S`, aligned for it.
        unsafe { bytes.as_mut_ptr().cast::<S>().write(state) };
        State {
            of: Some(TypeId::of::<S>()),
            lent: false,
            bytes,
        }
    }

    #[inline]
    fn read<S: Copy + 'static>(&self) -> S {
        assert_eq!(self.of, Some(TypeId::of::<S>()), "a state read as its type");
        // SAFETY: the bytes hold an `S`, written by `of`.
        unsafe { self.bytes.as_ptr().cast::<S>().read() }
    }
}

/// The state of the run in work lent to a closure, given back when this
/// drops, even by a panic.
struct Lent(*mut State);

impl Drop for Lent {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: the reference lent has ended.
        unsafe { (*self.0).lent = false };
    }
}

/// The state of the run in work on `thread` replaced by `state`: the one
/// it replaces.
#[inline]
fn swap_state(thread: NonNull<Thread>, state: State) -> State {
    let place = state_of(thread);
    // SAFETY: no reference into the state is alive (`lent`).
    unsafe {
        assert!(!(*place).lent, "a run is driven while its state is lent");
        std::mem::replace(&mut *place, state)
    }
}

/// The state of the run in work on `thread`.
#[inline]
fn state_now<S: Copy + 'static>(thread: NonNull<Thread>) -> S {
    // SAFETY: no reference into the state is alive (`lent`), as no frame
    // runs.
    unsafe { (*state_of(thread)).read() }
}

/// Where the stacks stood when a call began, from the floor of the run:
/// the coroutine of the call is begun there, and the lists made since are
/// the call's.
///
/// The plain function hands it to `begin`, and the writer cannot name
/// it.
#[derive(Clone, Copy, Debug)]
pub struct Mark {
    /// The entries of the value stack: the lists and the owned values
    /// made since are the call's.
    entries: u32,
}

/// How a call went: it ended, with its value; or its frame waits on the
/// stack, and its value is read once it ends (`taken`).
#[must_use = "a call that waits is read where it ends"]
pub enum Start<T> {
    Done(T),
    Waits(Waiting<T>),
}

/// The frame whose result a caller waits for, by its serial number.
pub struct Waiting<T> {
    serial: u64,
    of: PhantomData<fn() -> T>,
}

impl<T> Clone for Waiting<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Waiting<T> {}

/// What may be awaited in a run of lifetime `'run`: a call of a
/// `#[waits]` function, or a request of the engine.
pub trait Waitable<'run>: Sized {
    type Output;

    /// Runs it, as part of the call that began at `mark`: a coroutine it
    /// begins takes the frame of that call.
    fn start_at(self, run: Run<'run, '_>, mark: Mark) -> Start<Self::Output>;

    /// Runs it, as a call of its own: where it ends at once, the lists it
    /// made are freed (where it waits, its frame frees them as it ends).
    #[inline]
    fn start(self, run: Run<'run, '_>) -> Start<Self::Output> {
        let place = run.stacks();
        let mark = run.mark();
        let started = self.start_at(run, mark);
        if matches!(started, Start::Done(_)) {
            // SAFETY: no other borrow of the stacks is alive (`stacks`):
            // the call has ended.
            let stacks = unsafe { &mut *place.as_ptr() };
            stacks.values.free(mark.entries);
        }
        started
    }
}

/// A call of a `#[waits]` function: its plain function, its receiver,
/// its other arguments and its lists. It runs where it is awaited.
///
/// The plain function is a function for every lifetime of the call's
/// frame and of its lists, so a call names no opaque type, and a
/// recursive call that hands down a list of its own is a call like any
/// other.
#[must_use = "a waiting call runs only where it is awaited"]
pub struct Call<P, S, A, L> {
    plain: P,
    receiver: S,
    arguments: A,
    lists: L,
}

impl<P, S, A, L> Call<P, S, A, L> {
    #[doc(hidden)]
    pub fn new(plain: P, receiver: S, arguments: A, lists: L) -> Self {
        Call {
            plain,
            receiver,
            arguments,
            lists,
        }
    }
}

impl<'run, T, P, S, A, L> Waitable<'run> for Call<P, S, A, L>
where
    P: for<'callee> FnOnce(S, Entry<'run, 'callee, L>, A, Mark) -> Start<T>,
{
    type Output = T;

    #[inline]
    fn start_at(self, run: Run<'run, '_>, mark: Mark) -> Start<T> {
        (self.plain)(
            self.receiver,
            Entry {
                run: Run::new(run.thread),
                lists: self.lists,
                within: PhantomData,
            },
            self.arguments,
            mark,
        )
    }
}

/// What the plain function of a call is handed: its run, and the lists it was
/// given. `'frame` is the call's own, and the lists outlive it (`L:
/// 'frame`, which rustc infers from the fields), so a frame may keep them.
#[doc(hidden)]
pub struct Entry<'run, 'frame, L> {
    run: Run<'run, 'frame>,
    lists: L,
    within: PhantomData<&'frame L>,
}

impl<'run, 'frame, L> Entry<'run, 'frame, L> {
    #[doc(hidden)]
    pub fn open(self) -> (Run<'run, 'frame>, L) {
        (self.run, self.lists)
    }
}

/// A request awaited in a run: where it hands the engine a verb, the run
/// waits for the reply.
impl<'run, C> Waitable<'run> for C
where
    C: Coroutine<Reply, Yield = Verb> + Copy + HoldsNoRun + Unpin + 'run,
{
    type Output = C::Return;

    fn start_at(mut self, run: Run<'run, '_>, mark: Mark) -> Start<C::Return> {
        match Pin::new(&mut self).resume(Reply::Start) {
            CoroutineState::Complete(value) => Start::Done(value),
            CoroutineState::Yielded(verb) => {
                // SAFETY: no other borrow of the stacks is alive (`stacks`).
                let stacks = unsafe { &mut *run.stacks().as_ptr() };
                debug_assert!(stacks.waits.is_none(), "one verb waits at a time");
                stacks.waits = Some(verb);
                let at = stacks.reserve::<Request<C>>();
                // SAFETY: `reserve` made the frame for this type.
                let serial =
                    unsafe { stacks.seal(at, mark, Request::<C>::resume_frame, Request(self)) };
                Start::Waits(Waiting {
                    serial,
                    of: PhantomData,
                })
            }
        }
    }
}

/// The frame of a request that waits: resumed with the reply, it hands
/// it to the request.
#[derive(Clone, Copy)]
struct Request<C>(C);

impl<C: Coroutine<Reply, Yield = Verb> + Unpin> Request<C> {
    /// `resume_frame` for a request, whose resume takes no run.
    unsafe fn resume_frame(thread: NonNull<Thread>, at: usize) -> bool {
        // SAFETY: as `resume_frame`.
        unsafe { resume_frame::<'static, 'static, Self>(thread, at) }
    }
}

impl<'run, 'frame, C: Coroutine<Reply, Yield = Verb> + Unpin> Coroutine<Run<'run, 'frame>>
    for Request<C>
{
    type Yield = Pushed;
    type Return = C::Return;

    fn resume(self: Pin<&mut Self>, run: Run<'run, 'frame>) -> CoroutineState<Pushed, C::Return> {
        // SAFETY: no other borrow of the stacks is alive (`stacks`).
        let reply = unsafe { &mut *run.stacks().as_ptr() }
            .reply
            .take()
            .expect("a request is resumed with its reply");
        match Pin::new(&mut self.get_mut().0).resume(reply) {
            CoroutineState::Yielded(verb) => {
                // SAFETY: as above; the request runs no frame.
                unsafe { &mut *run.stacks().as_ptr() }.waits = Some(verb);
                CoroutineState::Yielded(Pushed)
            }
            CoroutineState::Complete(value) => CoroutineState::Complete(value),
        }
    }
}

/// The body of the call that began at `mark`: the coroutine `make` makes.
/// Its frame goes where the call began. It runs at once, in place, where
/// the native stack has room; it is written to its frame only where it
/// yields.
///
/// Its native frame is its own (`inline(never)`), so the coroutine takes
/// native stack only while it runs, not in the frame of every caller
/// that could make it.
///
/// The coroutine lives for `'frame`: it keeps what outlives the call, its
/// own lists and those its caller gave it, and no local of the call.
#[inline(never)]
pub fn begin<'run, 'frame, M, C>(run: Run<'run, 'frame>, mark: Mark, make: M) -> Start<C::Return>
where
    M: FnOnce() -> C,
    C: Coroutine<Run<'run, 'frame>, Yield = Pushed> + Frame + Unpin + 'frame,
{
    let place = run.stacks();
    // SAFETY: no other borrow of the stacks is alive (`stacks`).
    let stacks = unsafe { &mut *place.as_ptr() };
    let at = stacks.reserve::<C>();
    if stacks.nested >= DEPTH || luminus_structures::here() <= stacks.native_floor {
        // SAFETY: `reserve` made the frame for this type.
        let serial = unsafe { stacks.seal(at, mark, resume_frame::<'run, 'frame, C>, make()) };
        return Start::Waits(Waiting {
            serial,
            of: PhantomData,
        });
    }
    stacks.nested += 1;
    let mut coroutine = make();
    let state = Pin::new(&mut coroutine).resume(run);
    // SAFETY: the resume has ended, and with it every borrow it made.
    let stacks = unsafe { &mut *place.as_ptr() };
    stacks.nested -= 1;
    match state {
        CoroutineState::Complete(value) => {
            debug_assert_eq!(
                stacks.frames.len(),
                at + size_of::<C>() + size_of::<Header>(),
                "a frame that ends has no frame above it"
            );
            stacks.frames.truncate(at);
            Start::Done(value)
        }
        CoroutineState::Yielded(Pushed) => {
            // SAFETY: `reserve` made the frame for this type.
            let serial =
                unsafe { stacks.seal(at, mark, resume_frame::<'run, 'frame, C>, coroutine) };
            Start::Waits(Waiting {
                serial,
                of: PhantomData,
            })
        }
    }
}

/// The result of the frame a caller waited for, once resumed.
///
/// # Panics
///
/// Where the slot holds no result of that frame: a `Waiting` read twice,
/// or read before its frame ended. The macro writes neither.
#[doc(hidden)]
pub fn taken<T>(run: Run<'_, '_>, waiting: Waiting<T>) -> T {
    // SAFETY: no other borrow of the stacks is alive (`stacks`).
    let stacks = unsafe { &mut *run.stacks().as_ptr() };
    assert_eq!(
        stacks.result_of.take(),
        Some(waiting.serial),
        "a result is read once, after its frame ended"
    );
    // SAFETY: the slot holds the result of the frame of this serial,
    // whose type is `T`: a `Waiting<T>` is made only by the push of a
    // frame whose result is `T`, and serials are not reused.
    unsafe { stacks.result.as_ptr().cast::<T>().read_unaligned() }
}

/// How many lists are alive on this thread: the tests count that a call
/// frees what it made.
#[doc(hidden)]
#[must_use]
pub fn lists_alive() -> usize {
    // SAFETY: no other borrow of the stacks is alive (`stacks`).
    unsafe { &*stacks_of(thread()).as_ptr() }.values.alive()
}

/// `operation` on the value stack `run` is on, which it borrows alone:
/// it runs no frame.
#[inline]
fn value_stack<R>(run: Run<'_, '_>, operation: impl FnOnce(&mut ValueStack) -> R) -> R {
    // SAFETY: no other borrow of the stacks is alive (`stacks`), and
    // `operation` runs no frame.
    let values = unsafe { &mut (*run.stacks().as_ptr()).values };
    operation(values)
}

/// How many values runs own on this thread: the tests count that a call
/// drops what it made.
#[doc(hidden)]
#[must_use]
pub fn owned_alive() -> usize {
    // SAFETY: no other borrow of the stacks is alive (`stacks`).
    unsafe { &*stacks_of(thread()).as_ptr() }
        .values
        .owned_alive()
}

/// After the bytes of each frame.
#[derive(Clone, Copy)]
#[repr(C)]
struct Header {
    /// `resume_frame` of the frame's type.
    resume: unsafe fn(NonNull<Thread>, usize) -> bool,
    /// The bytes of the frame's coroutine.
    size: usize,
    serial: u64,
    /// Where the lists and the owned values of its call start, from the
    /// floor of the run: they are freed when it ends.
    entries: u32,
}

/// The stacks the runs of a thread work on: the frame stack, and what a
/// frame hands the driver and the driver hands back. A run owns their top
/// from when it is driven to when it ends or waits, and leaves them as it
/// found them: so nothing on them outlives a step of a rule, and no
/// answer depends on what ran on the thread before.
pub(crate) struct RunStacks {
    frames: Vec<MaybeUninit<u8>>,
    /// Where the run in work starts on the frame stack.
    floor: usize,
    /// Frames running in place, nested on the native stack.
    nested: u32,
    /// The lowest address a frame may begin at in place: below it, the
    /// frame waits for the driver, so native stack use is bounded
    /// whatever the depth of the calls. Read when the first run opens.
    native_floor: usize,
    /// The verb the frame on top waits on.
    waits: Option<Verb>,
    /// The reply the frame on top is resumed with.
    reply: Option<Reply>,
    /// The result of the frame that ended last, and its serial.
    result: Vec<MaybeUninit<u8>>,
    result_of: Option<u64>,
    /// The next serial of a frame.
    serial: u64,
    /// The lists of the runs and the values they own.
    values: ValueStack,
}

/// What a driven run came to: its value and its state, or the verb it
/// waits on and the run, saved with its state.
#[must_use]
pub enum Driven<'run, T, S = ()> {
    Done(T, S),
    Waits(Verb, Paused<'run, T, S>),
}

impl<T: Copy, S: Copy> Clone for Driven<'_, T, S> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: Copy, S: Copy> Copy for Driven<'_, T, S> {}

/// A run that waits, saved: the bytes of its frames and its lists, in a
/// `Kept`, and its state. A copy is taken up on its own.
pub struct Paused<'run, T, S = ()> {
    frames: Array<MaybeUninit<u8>>,
    values: SavedStack,
    serial: u64,
    root: Waiting<T>,
    state: S,
    lifetime: PhantomData<fn(&'run ()) -> &'run ()>,
}

impl<T, S: Copy> Paused<'_, T, S> {
    /// The state the run is taken up with.
    pub fn state(&self) -> S {
        self.state
    }

    /// The state the run is taken up with, to change before it is.
    pub fn state_mut(&mut self) -> &mut S {
        &mut self.state
    }
}

impl<T, S: Copy> Clone for Paused<'_, T, S> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T, S: Copy> Copy for Paused<'_, T, S> {}

impl<T, S> std::fmt::Debug for Paused<'_, T, S> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "Paused({} bytes)", self.frames.len())
    }
}

/// The run of `call` with the state `state`, on top of this thread's
/// stacks, until it ends or waits: the plain entry of a waiting call.
/// `call` holds no list: a run counts its lists from its own floor.
pub fn drive<'run, W: Waitable<'run> + HoldsNoValues, S: Copy + 'static>(
    kept: &Kept,
    state: S,
    call: W,
) -> Driven<'run, W::Output, S> {
    let opened = Opened::new(State::of(state));
    match call.start(Run::new(opened.thread)) {
        Start::Done(value) => Driven::Done(value, state_now(opened.thread)),
        Start::Waits(root) => go_on(opened.thread, kept, root),
    }
}

/// `paused` taken up on top of this thread's stacks with the reply to
/// its verb, until it ends or waits again.
pub fn take_up<'run, T, S: Copy + 'static>(
    kept: &Kept,
    paused: Paused<'run, T, S>,
    reply: Reply,
) -> Driven<'run, T, S> {
    let opened = Opened::new(State::of(paused.state));
    // SAFETY: no other borrow of the stacks is alive (`stacks`).
    let stacks = unsafe { &mut *stacks_of(opened.thread).as_ptr() };
    stacks.frames.extend_from_slice(paused.frames.read(kept));
    stacks.values.restore(kept, paused.values);
    stacks.serial = stacks.serial.max(paused.serial);
    stacks.reply = Some(reply);
    go_on(opened.thread, kept, paused.root)
}

/// A run opened on top of this thread's stacks, above the run in work if
/// there is one. Dropped, even by a panic, it leaves the stacks as it
/// found them.
struct Opened {
    thread: NonNull<Thread>,
    floor: usize,
    lists: usize,
    nested: u32,
    /// The state of the run under it.
    state: State,
}

impl Opened {
    fn new(state: State) -> Self {
        let thread = thread();
        let state = swap_state(thread, state);
        // SAFETY: no other borrow of the stacks is alive (`stacks`).
        let stacks = unsafe { &mut *stacks_of(thread).as_ptr() };
        debug_assert!(stacks.waits.is_none() && stacks.reply.is_none());
        if stacks.native_floor == 0 {
            stacks.native_floor = luminus_structures::native_floor();
        }
        let opened = Opened {
            thread,
            floor: stacks.floor,
            lists: stacks.values.floor,
            nested: stacks.nested,
            state,
        };
        stacks.floor = stacks.frames.len();
        stacks.values.floor += stacks.values.mark() as usize;
        stacks.nested = 0;
        opened
    }
}

impl Drop for Opened {
    fn drop(&mut self) {
        // SAFETY: no other borrow of the stacks is alive (`stacks`).
        let stacks = unsafe { &mut *stacks_of(self.thread).as_ptr() };
        stacks.frames.truncate(stacks.floor);
        stacks.values.free(0);
        stacks.floor = self.floor;
        stacks.values.floor = self.lists;
        stacks.nested = self.nested;
        stacks.waits = None;
        stacks.reply = None;
        swap_state(self.thread, self.state);
    }
}

impl RunStacks {
    const fn new() -> Self {
        RunStacks {
            frames: Vec::new(),
            floor: 0,
            nested: 0,
            native_floor: 0,
            waits: None,
            reply: None,
            result: Vec::new(),
            result_of: None,
            serial: 0,
            values: ValueStack::new(),
        }
    }

    /// Room for a frame of a coroutine of type `C`, on top: where its
    /// bytes go. Its bytes and its header are written only where it
    /// yields (`seal`).
    #[inline]
    fn reserve<C>(&mut self) -> usize {
        let at = self.frames.len();
        let needed = size_of::<C>() + size_of::<Header>();
        self.frames.reserve(needed);
        // SAFETY: the bytes are `MaybeUninit`, so they need no value, and
        // the stack has room for them.
        unsafe { self.frames.set_len(at + needed) };
        at
    }

    /// Writes `coroutine` into its frame at `at`, with the header of its
    /// call, which began at `mark`: its serial, which it gives.
    ///
    /// # Safety
    ///
    /// `reserve::<C>` made the frame at `at`, and `resume` is
    /// `resume_frame` of `C`.
    unsafe fn seal<C>(
        &mut self,
        at: usize,
        mark: Mark,
        resume: unsafe fn(NonNull<Thread>, usize) -> bool,
        coroutine: C,
    ) -> u64 {
        let serial = self.serial;
        self.serial += 1;
        let size = size_of::<C>();
        // SAFETY: the frame holds `size` bytes and a header at `at`.
        unsafe {
            let base = self.frames.as_mut_ptr().add(at);
            base.cast::<C>().write_unaligned(coroutine);
            base.add(size).cast::<Header>().write_unaligned(Header {
                resume,
                size,
                serial,
                entries: mark.entries,
            });
        }
        serial
    }

    /// Writes `coroutine`, which yielded again, back into its frame at
    /// `at`.
    ///
    /// # Safety
    ///
    /// `seal::<C>` wrote the frame at `at`.
    unsafe fn write<C>(&mut self, at: usize, coroutine: C) {
        // SAFETY: the frame holds `size_of::<C>()` bytes at `at`.
        unsafe {
            self.frames
                .as_mut_ptr()
                .add(at)
                .cast::<C>()
                .write_unaligned(coroutine);
        }
    }

    fn header_below(&self, end: usize) -> Header {
        assert!(end >= self.floor + size_of::<Header>());
        // SAFETY: a header ends at `end`, written by `reserve`.
        unsafe {
            self.frames
                .as_ptr()
                .add(end - size_of::<Header>())
                .cast::<Header>()
                .read_unaligned()
        }
    }

    fn put<T>(&mut self, serial: u64, value: T) {
        if self.result.len() < size_of::<T>() {
            self.result.resize(size_of::<T>(), MaybeUninit::uninit());
        }
        // SAFETY: the slot holds `size_of::<T>()` bytes.
        unsafe { self.result.as_mut_ptr().cast::<T>().write_unaligned(value) };
        self.result_of = Some(serial);
    }
}

/// Resumes the frame of type `C` at `at`. Where it ends, its frame is
/// popped and its result put in the slot: `true`.
///
/// # Safety
///
/// `reserve::<C>` made the frame at `at`, and a coroutine was written to
/// it; it is the frame on top.
unsafe fn resume_frame<'run: 'frame, 'frame, C>(thread: NonNull<Thread>, at: usize) -> bool
where
    C: Coroutine<Run<'run, 'frame>, Yield = Pushed> + Unpin,
{
    let stacks = stacks_of(thread);
    let mut coroutine: C = {
        // SAFETY: the frame holds a coroutine of type `C`, whose bytes
        // are a whole value (`Frame`).
        unsafe {
            (*stacks.as_ptr())
                .frames
                .as_ptr()
                .add(at)
                .cast::<C>()
                .read_unaligned()
        }
    };
    let state = Pin::new(&mut coroutine).resume(Run::new(thread));
    // SAFETY: the resume has ended, and no other borrow of the stacks is
    // alive.
    let stacks = unsafe { &mut *stacks.as_ptr() };
    match state {
        CoroutineState::Yielded(Pushed) => {
            // SAFETY: the frame at `at` is of type `C`.
            unsafe { stacks.write(at, coroutine) };
            false
        }
        CoroutineState::Complete(value) => {
            let header = stacks.header_below(at + size_of::<C>() + size_of::<Header>());
            debug_assert_eq!(
                stacks.frames.len(),
                at + size_of::<C>() + size_of::<Header>(),
                "a frame that ends has no frame above it"
            );
            stacks.frames.truncate(at);
            stacks.values.free(header.entries);
            stacks.put(header.serial, value);
            true
        }
    }
}

/// Drives the run in work from its frame on top until its root ends, or
/// a frame waits on a verb.
fn go_on<'run, T, S: Copy + 'static>(
    thread: NonNull<Thread>,
    kept: &Kept,
    root: Waiting<T>,
) -> Driven<'run, T, S> {
    let stacks = stacks_of(thread);
    loop {
        // SAFETY: no other borrow of the stacks is alive between resumes.
        let state = unsafe { &mut *stacks.as_ptr() };
        if let Some(verb) = state.waits.take() {
            let paused = Paused {
                frames: Array::of(state.frames[state.floor..].iter().copied(), kept),
                values: state.values.save(kept),
                serial: state.serial,
                root,
                state: state_now(thread),
                lifetime: PhantomData,
            };
            return Driven::Waits(verb, paused);
        }
        if state.frames.len() == state.floor {
            return Driven::Done(taken(Run::new(thread), root), state_now(thread));
        }
        let top = state.frames.len();
        let header = state.header_below(top);
        let at = top - size_of::<Header>() - header.size;
        // SAFETY: the header on top was written for the frame under it.
        unsafe { (header.resume)(thread, at) };
    }
}
