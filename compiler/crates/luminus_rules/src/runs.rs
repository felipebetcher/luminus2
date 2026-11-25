//! Computations as coroutines that wait in place: a run, its frame stack
//! and its driver.
//!
//! A function marked `#[waits]` (`luminus_rule`) gives a `Call`, a value
//! that runs nothing until it is awaited: its plain function, as a
//! function pointer, with its receiver and its arguments.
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
//! gives the verb to whoever drives the run (`drive`), and the run's
//! frame stack and region are moved out into the run paused (`Paused`),
//! nothing copied. Taken up with the reply (`take_up`), they are moved
//! back, and the frame on top reads the reply. A copy of a paused run
//! copies the bytes of its frames and shares what the run froze, and each
//! copy is taken up on its own: that is what a trial needs. A read of
//! content that never changes, what a hole's maker said or a set in the
//! order by structure, is no verb: the driver lends its reader, and the
//! read is a call where it is awaited (`runs/content.rs`).
//!
//! A run's frame stack is a growable array of bytes, its own. A frame is the bytes of
//! a coroutine, then a header: how to resume it, its size, where the
//! run's region stood when its call began, and its serial number. Its
//! room is reserved where its call begins, and its bytes and header are
//! written only where it yields (`seal`): a frame that ends in place is
//! never written, and takes no serial. The driver resumes the frame on
//! top by reading it out to the native
//! stack, resuming it there, and writing it back where it yields. A
//! frame that ends leaves its result in the result slot, marked with its
//! serial, and the frame under it reads it there (`taken`).
//!
//! What a frame keeps across an `.await` that is not `Copy` is frozen in
//! the run's region (`runs/region.rs`, `runs/frozen.rs`). Where a call
//! whose result holds no borrow ends, in place or as a frame, the region
//! is given back to where it stood when the call began: what it froze is
//! reachable through its result alone (`runs/gives_back.rs`). A paused
//! run keeps its region, so a call gives back across a pause. A copy
//! shares what the run froze before it, and then each frame of either,
//! taken up, gives back to the start of a region of its own
//! (`give_back_to_start`).
//!
//! Each thread has its stacks and its state (`THREAD`), and a run is
//! driven on those of the thread that drives it. The driver reads their
//! address once, and every call of the run is handed it in its `Run`, so
//! no operation of a call looks the thread-local up. A frame holds no
//! address of another frame, and offsets count from the start of its
//! run's frame stack, so a paused run is taken up above any run in work. rustc
//! keeps a borrowed local of a coroutine at every yield, so a frame holds
//! a `Run`, with the address of the stacks it began on: a run is taken
//! up on the thread that paused it, whose stacks have that one address
//! for the thread's life (`Paused` is neither `Send` nor `Sync`).
//!
//! What the types force:
//!
//! - A frame is `Frame`: it is `Copy`, so it holds no owner, and its
//!   bytes may be copied, moved and written twice.
//! - A frame lives for `'frame`, the lifetime of its call (`Run<'run,
//!   'frame>`): it keeps what outlives the run, and no borrow of a local
//!   of its call or of its caller, whose frame may end, or be saved and
//!   taken up elsewhere, while it waits.
//! - What it froze outlives no run (`'run` is fresh for each run), and a
//!   call that gives it back returns nothing that reaches it.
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
//!   push frames and grow them, or set the frame stack aside for a run
//!   nested in it; frames are found by offsets, read again after each
//!   resume.
//! - A result is read as its type only where the slot holds the result
//!   of the frame the reader's `Waiting` names, by serial; serials are
//!   never reused on a thread's stacks, and a run taken up moves the
//!   counter past every serial it holds.
//! - A borrow of a thread's stacks lasts one operation that runs no
//!   frame (`stacks`), so two are never alive at once.
//! - Every `Run` holds the address of the stacks of the thread it is
//!   used on: the driver makes it there, a call hands it on, and a frame
//!   is resumed only on the thread that paused it, as `Run` and `Paused`
//!   cross no thread.
//! - A paused run is taken up only within `'run`, which outlives every
//!   borrow its frames hold.
//! - The region is given back to a call's mark only where the call has
//!   ended and its result holds no borrow (`gives_back.rs`): what its
//!   caller holds was frozen before the mark, and nothing frozen since
//!   is reachable.
//!
//! Time: per call, a reserve of its frame, its run in place, and a write
//! of it where it yields. Per resume by the driver, a read and a write of the frame.
//! Pausing and taking up move the run's frame stack and its region, O(1);
//! a copy copies the bytes of its frames, and taking it up walks their
//! headers once. Space: the frames of the calls in progress, and what
//! they froze, until the call that gives it back ends, the run paused or
//! not; and what a run froze before a copy was made of it, until the last
//! copy ends.

#![allow(unsafe_code)]

use std::any::TypeId;
use std::cell::{Cell, UnsafeCell};
use std::marker::PhantomData;
use std::mem::{MaybeUninit, align_of, size_of};
use std::ops::{Coroutine, CoroutineState};
use std::pin::Pin;
use std::ptr::NonNull;
use std::rc::Rc;

use luminus_structures::Shareable;

use crate::verbs::{Reply, Verb};

mod content;
mod frozen;
mod gives_back;
mod region;

pub use content::{Content, InOrder, ReadDescription, ReadInOrder, reading};
pub use frozen::{FrozenArray, FrozenList, FrozenMap};
use gives_back::GivesBack;
pub use region::{
    Chain, HELD_BUCKETS, HoldsNoRegion, InRun, Region, RegionMeasure, Spent, held_bucket,
    held_of_bucket, region_measure,
};
use region::{PausedRegion, RegionMark, Regions, SharedRegion};

/// How many frames may run in place, nested on the native stack, before
/// a call waits for the driver: where frames run, never what they give.
const DEPTH: u32 = 48;

/// What a frame yields: a frame was pushed above it, which runs first.
#[derive(Clone, Copy, Debug)]
pub struct Pushed;

/// A coroutine that may be kept in a frame: `Copy`, so it holds no owner
/// (a `Vec`, a `Box`); and `Shareable`, so it reaches no cell, and the
/// copies of a paused run cannot see each other's changes. What it keeps
/// across an `.await` that is neither is frozen in the run's region
/// (`Region`).
pub trait Frame: Copy + Shareable {}

impl<T: Copy + Shareable> Frame for T {}

/// The body of a `#[waits]` function, which `begin` asks to be `Copy`
/// twice: as a `Frame`, where rustc names the local kept across an
/// `.await` that is not `Copy`, and as this trait, whose error says what
/// to write in its place. It is a coroutine's alone, so rustc suggests
/// no borrow of the body.
#[diagnostic::on_unimplemented(
    message = "a `#[waits]` function keeps across an `.await` only what is `Copy`: a trial copies its run",
    label = "this function keeps across an `.await` a local that is not `Copy`: the error above names it",
    note = "keep what grows across waits in the world's `Kept` (an `Array`, a `Dictionary`, a `Boxed`), or frozen in the run's region",
    note = "a loop whose body waits goes over `indices`",
    note = "a closure kept across an `.await` is `move`"
)]
pub trait KeptAcrossWaits<Resume> {}

#[diagnostic::do_not_recommend]
impl<C: Coroutine<Resume> + Copy, Resume> KeptAcrossWaits<Resume> for C {}

/// What a call holds of its run, passed to every call by the macro, in
/// a binding no writer can name: the address of the stacks and the state of its thread. It is
/// neither `Send` nor `Sync`, and a paused run is taken up on its thread,
/// so a `Run` kept in a frame, or copied, reaches the stacks the run is
/// on.
///
/// `'run` is the lifetime of the run, the same for every call of it, and
/// `'frame` the call's own, shorter (`'run: 'frame`, which rustc infers
/// from the fields). The plain function of a call is a function for every
/// `'frame`, so inside it `'frame` is a lifetime of its own: what outlives
/// it is what outlives `'run`, and no local of the call. Both are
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

// SAFETY: a `Run` reaches the stacks and the state of the run in work on
// its thread, which no two runs share: a paused run's copies are each
// taken up onto the stacks with a state and a region of its own
// (`take_up`), so no copy sees another's changes through a `Run`.
unsafe impl Shareable for Run<'_, '_> {}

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
    pub(crate) fn state<S: Copy + 'static, R>(self, change: impl FnOnce(&mut S) -> R) -> R {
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

    /// Where the run's region stands.
    #[inline]
    fn mark(self) -> Mark {
        // SAFETY: no other reference to the regions is alive: no freeze
        // runs.
        Mark {
            region: unsafe { &*region::region_of(self.thread) }.mark(),
        }
    }

    /// Gives back what the run froze since `mark`, where a call whose
    /// result is an `R` ends: where `R` holds no borrow, nothing it froze
    /// is reachable (`gives_back.rs`).
    #[inline]
    fn ended<R>(self, mark: RegionMark) {
        if R::gives_back() {
            // SAFETY: the call that began at `mark` has ended, and what
            // it froze is reachable through its result alone, which holds
            // no borrow; no other reference to the regions is alive.
            unsafe { (*region::region_of(self.thread)).give_back(mark) }
        }
    }
}

/// What the runs of a thread work on: its stacks, and the state of the
/// run in work. The state is apart from the stacks, so a reference into
/// it lent to a closure is not reached by a borrow of the stacks.
pub(crate) struct Thread {
    stacks: UnsafeCell<RunStacks>,
    state: UnsafeCell<State>,
    regions: UnsafeCell<Regions>,
    /// The bytes the regions of its runs hold, for the measure.
    held: region::HeldBytes,
    /// The reader of content its driver lends the runs (`content.rs`).
    content: content::Lent,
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
            regions: UnsafeCell::new(Regions::new()),
            held: region::HeldBytes::new(),
            content: std::cell::Cell::new(None),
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

/// Where the run's region stood when a call began: what was frozen since
/// is the call's, given back where it ends if its result holds no borrow.
///
/// The plain function hands it to `begin`, and the writer cannot name
/// it.
#[derive(Clone, Copy, Debug)]
pub struct Mark {
    region: RegionMark,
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

    /// Runs it, as a call of its own.
    #[inline]
    fn start(self, run: Run<'run, '_>) -> Start<Self::Output> {
        self.start_at(run, run.mark())
    }
}

/// A call of a `#[waits]` function: its plain function, its receiver
/// and its other arguments. It runs where it is awaited.
///
/// The plain function is a function for every lifetime of its run and of
/// the call's frame, so a call names no opaque type and no run: a
/// recursive call is a call like any other, and a call made before its
/// run is begun in it (`Begins`). `M` is what the frames of the call keep
/// that must outlive the run: the function's named lifetimes and type
/// parameters, and `Self` where the receiver is taken by value. A call is
/// awaited only in a run they outlive, and its plain function is handed
/// that as `Outlives`.
#[must_use = "a waiting call runs only where it is awaited"]
pub struct Call<P, S, A, M> {
    plain: P,
    receiver: S,
    arguments: A,
    outlives: PhantomData<fn() -> M>,
}

impl<P: Copy, S: Copy, A: Copy, M> Clone for Call<P, S, A, M> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<P: Copy, S: Copy, A: Copy, M> Copy for Call<P, S, A, M> {}

impl<P, S, A, M> Call<P, S, A, M> {
    #[doc(hidden)]
    pub fn new(plain: P, receiver: S, arguments: A) -> Self {
        Call {
            plain,
            receiver,
            arguments,
            outlives: PhantomData,
        }
    }
}

/// What the plain function of a call is handed: that `M` outlives the run
/// `'run`. Its type says it, so the body of the plain function knows it
/// without a bound that would fix `'run` in the call's type; only a call
/// awaited in such a run makes one.
#[doc(hidden)]
pub struct Outlives<'run, M>(PhantomData<fn(&'run ()) -> &'run ()>, PhantomData<&'run M>);

impl<'run, T, P, S, A, M: 'run> Waitable<'run> for Call<P, S, A, M>
where
    P: for<'callee> FnOnce(S, Entry<'run, 'callee>, A, Mark, Outlives<'run, M>) -> Start<T>,
{
    type Output = T;

    #[inline]
    fn start_at(self, run: Run<'run, '_>, mark: Mark) -> Start<T> {
        (self.plain)(
            self.receiver,
            Entry {
                run: Run::new(run.thread),
            },
            self.arguments,
            mark,
            Outlives(PhantomData, PhantomData),
        )
    }
}

/// What may begin in a run of any lifetime `'run` that `'outer` outlives:
/// a call made before its run, as the engine makes the call of a rule
/// and then drives it (`drive`), and what brackets one (an attempt).
pub trait Begins<'outer>: Sized {
    type Output;

    /// Runs it in a run `'outer` outlives, as part of the call that began
    /// at `mark`.
    fn start_within<'run>(self, run: Run<'run, '_>, mark: Mark) -> Start<Self::Output>
    where
        'outer: 'run;

    /// Begins the run of `root` with it.
    fn begin<'run>(self, root: Root<'run, 'outer>) -> Begun<Self::Output> {
        root.begin(Inside::new(self))
    }
}

impl<'outer, T, P, S, A, M: 'outer> Begins<'outer> for Call<P, S, A, M>
where
    P: for<'run, 'callee> FnOnce(S, Entry<'run, 'callee>, A, Mark, Outlives<'run, M>) -> Start<T>,
{
    type Output = T;

    #[inline]
    fn start_within<'run>(self, run: Run<'run, '_>, mark: Mark) -> Start<T>
    where
        'outer: 'run,
    {
        Waitable::<'run>::start_at(self, run, mark)
    }
}

/// A request made before its run: a coroutine that hands the engine verbs
/// and is given their replies, as a language interpreted by one rule is.
impl<'outer, C> Begins<'outer> for C
where
    C: Coroutine<Reply, Yield = Verb> + Copy + Unpin + 'outer,
{
    type Output = C::Return;

    #[inline]
    fn start_within<'run>(self, run: Run<'run, '_>, mark: Mark) -> Start<C::Return>
    where
        'outer: 'run,
    {
        Waitable::<'run>::start_at(self, run, mark)
    }
}

/// What begins within `'outer`, awaited in a run it outlives.
pub(crate) struct Inside<'outer, B> {
    begins: B,
    outer: PhantomData<fn(&'outer ()) -> &'outer ()>,
}

impl<B: Copy> Clone for Inside<'_, B> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<B: Copy> Copy for Inside<'_, B> {}

impl<B> Inside<'_, B> {
    pub(crate) fn new(begins: B) -> Self {
        Inside {
            begins,
            outer: PhantomData,
        }
    }
}

impl<'run, 'outer: 'run, B: Begins<'outer>> Waitable<'run> for Inside<'outer, B> {
    type Output = B::Output;

    #[inline]
    fn start_at(self, run: Run<'run, '_>, mark: Mark) -> Start<B::Output> {
        self.begins.start_within(run, mark)
    }
}

/// The region of the run it is awaited in (`region`).
#[derive(Clone, Copy)]
pub struct HereRegion;

/// The region of the run it is awaited in: where a function the engine
/// begins, which no caller hands a region, freezes what it keeps.
pub fn region() -> HereRegion {
    HereRegion
}

impl<'run> Waitable<'run> for HereRegion {
    type Output = Region<'run>;

    #[inline]
    fn start_at(self, run: Run<'run, '_>, _: Mark) -> Start<Region<'run>> {
        Start::Done(Region::new(run.thread))
    }
}

/// What the plain function of a call is handed: its run, for `'frame`,
/// the call's own lifetime.
#[doc(hidden)]
pub struct Entry<'run, 'frame> {
    run: Run<'run, 'frame>,
}

impl<'run, 'frame> Entry<'run, 'frame> {
    #[doc(hidden)]
    pub fn open(self) -> Run<'run, 'frame> {
        self.run
    }
}

/// A request awaited in a run: where it hands the engine a verb, the run
/// waits for the reply.
impl<'run, C> Waitable<'run> for C
where
    C: Coroutine<Reply, Yield = Verb> + Copy + Unpin + 'run,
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
/// The coroutine lives for `'frame`: it keeps what outlives the call,
/// and no local of the call. Where it ends here, what it froze is given
/// back if its result holds no borrow.
#[inline(never)]
pub fn begin<'run, 'frame, M, C>(run: Run<'run, 'frame>, mark: Mark, make: M) -> Start<C::Return>
where
    M: FnOnce() -> C,
    C: Coroutine<Run<'run, 'frame>, Yield = Pushed>
        + Frame
        + KeptAcrossWaits<Run<'run, 'frame>>
        + Unpin
        + 'frame,
{
    let place = run.stacks();
    // SAFETY: no other borrow of the stacks is alive (`stacks`).
    let stacks = unsafe { &mut *place.as_ptr() };
    let at = stacks.reserve::<C>();
    if stacks.fuel.spends == Spends::Calls {
        if stacks.fuel.left == 0 {
            stacks.stopped = Some(Stopped::Spent);
        } else {
            stacks.fuel.left -= 1;
        }
    }
    if stacks.stopped.is_some()
        || stacks.nested >= DEPTH
        || luminus_structures::here() <= stacks.native_floor
    {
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
            run.ended::<C::Return>(mark.region);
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

/// The bytes the region of the run in work on this thread holds, and
/// the values it owns: the tests count that a call gives back what it
/// froze.
#[doc(hidden)]
#[must_use]
pub fn region_in_use() -> (usize, usize) {
    // SAFETY: no other reference to the regions is alive: no freeze runs.
    unsafe { &*region::region_of(thread()) }.in_use()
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
    /// Where the run's region stood when its call began: what was frozen
    /// since is given back where it ends, if its result holds no borrow.
    region: RegionMark,
}

/// The stacks the runs of a thread work on: the frame stack of the run in
/// work, and what a frame hands the driver and the driver hands back. A
/// run's frame stack is its own: it is moved in where the run is driven or
/// taken up, and out where it waits, so a pause copies no frame; the
/// stack of the run under it is put back where it ends or waits
/// (`Opened`). So nothing on them outlives a step of a rule, and no
/// answer depends on what ran on the thread before.
pub(crate) struct RunStacks {
    /// The frames of the run in work, its root first.
    frames: Vec<MaybeUninit<u8>>,
    /// Frame stacks of runs that ended, emptied, for the runs that begin:
    /// where frames are kept, never what they hold.
    spare: Vec<Vec<MaybeUninit<u8>>>,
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
    /// The fuel the run in work has left, and whether it is stopped: then
    /// every frame yields up to the driver, which ends the run.
    pub(crate) fuel: Fuel,
    pub(crate) stopped: Option<Stopped>,
}

/// Why a run is stopped, which its driver ends whatever its frames do.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Stopped {
    /// It began a waiting call or did work past its fuel
    /// (`Driven::Spent`).
    Spent,
    /// It read content its driver lent no reader of (`Driven::Unlent`).
    Unlent,
}

/// What a run's fuel counts, as its world says (`Runs::SPENDS`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Spends {
    /// Each waiting call it begins, and the work its rules say they do
    /// (`Region::spend`): how the kernel of today bounds its runs, whose
    /// evaluator says no work of its own. How a rule is cut into calls
    /// moves the bound, so it goes with that kernel.
    Calls,
    /// The work its rules say they do alone (`Region::spend`), the same
    /// however a rule is cut into calls.
    Work,
}

/// The fuel of a run: what it has left, and what spends it.
#[derive(Clone, Copy, Debug)]
pub struct Fuel {
    pub left: u64,
    pub spends: Spends,
}

impl Fuel {
    /// `left` of fuel, spent by each waiting call begun and by work.
    pub const fn calls(left: u64) -> Fuel {
        Fuel {
            left,
            spends: Spends::Calls,
        }
    }
}

/// What a driven run came to: its value, its state and the fuel it left;
/// or the verb it waits on and the run, saved with its state; or that it
/// began a waiting call past its fuel, and was ended there; or that it
/// read content its driver lent no reader of (`content.rs`), and was
/// ended there.
#[must_use]
pub enum Driven<'outer, T, S = ()> {
    Done(T, S, u64),
    Waits(Verb, Paused<'outer, T, S>),
    Spent(S),
    Unlent(S),
}

impl<T: Clone, S: Copy> Clone for Driven<'_, T, S> {
    fn clone(&self) -> Self {
        match self {
            Driven::Done(value, state, fuel) => Driven::Done(value.clone(), *state, *fuel),
            Driven::Waits(verb, paused) => Driven::Waits(*verb, paused.clone()),
            Driven::Spent(state) => Driven::Spent(*state),
            Driven::Unlent(state) => Driven::Unlent(*state),
        }
    }
}

/// A run that waits, saved: its frame stack and its region, its own,
/// moved out of the thread where it paused, with its state and its fuel.
/// Its frames hold what outlives `'outer`, so it lives no longer. A
/// copy (`clone`, a trial) copies the bytes of its frames, and shares
/// with the run what the run froze until then (`PausedRegion::copy`); each
/// is taken up on its own.
pub struct Paused<'outer, T, S = ()> {
    frames: Vec<MaybeUninit<u8>>,
    /// In a cell, as a copy made of the run shares its region from there.
    region: Cell<PausedRegion>,
    serial: u64,
    root: Waiting<T>,
    state: S,
    fuel: Fuel,
    outer: PhantomData<&'outer ()>,
    /// Neither `Send` nor `Sync`: its frames hold the address of the
    /// stacks of the thread they ran on (`Run`), so it is taken up there.
    thread: PhantomData<*const ()>,
}

// SAFETY: the cell holds where the run's region is kept, never what a
// frame reads: a copy moves the chunks of the run behind a count it shares
// with the run (`PausedRegion::copy`), and every frame of either reads
// the same bytes where they were frozen. The rest is the bytes of its
// frames, `Shareable` as each frame is, and its state.
unsafe impl<T, S: Shareable> Shareable for Paused<'_, T, S> {}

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
    /// A copy of the run: O(the bytes of its frames).
    fn clone(&self) -> Self {
        let mut region = self.region.take();
        let copied = region.copy();
        self.region.set(region);
        Paused {
            frames: self.frames.clone(),
            region: Cell::new(copied),
            serial: self.serial,
            root: self.root,
            state: self.state,
            fuel: self.fuel,
            outer: PhantomData,
            thread: PhantomData,
        }
    }
}

impl<T, S> std::fmt::Debug for Paused<'_, T, S> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "Paused({} bytes)", self.frames.len())
    }
}

/// What `drive` hands the `begin` of a run, for the run's own lifetime
/// `'run`: its region, and the one call the run begins with (`begin`).
/// `'outer` outlives `'run`, by its type: what `begin` holds for `'outer`
/// it may hand the run.
pub struct Root<'run, 'outer> {
    thread: NonNull<Thread>,
    run: PhantomData<fn(&'run ()) -> &'run ()>,
    within: PhantomData<&'run &'outer ()>,
}

/// The call a run began with, begun: what `begin` gives `drive`. It
/// names no `'run`, so nothing frozen in the run leaves it this way.
pub struct Begun<T>(Start<T>);

impl<'run> Root<'run, '_> {
    /// The region of the run: where its frames freeze what they keep
    /// across an `.await`.
    pub fn region(&self) -> Region<'run> {
        Region::new(self.thread)
    }

    /// Begins the run with `call`.
    pub fn begin<W: Waitable<'run>>(self, call: W) -> Begun<W::Output> {
        Begun(call.start(Run::new(self.thread)))
    }
}

/// The run `begin` begins, with the state `state` and the waiting calls
/// it may begin, `fuel`, on this thread's stacks, above the run in work
/// if there is one, until it ends or waits: the plain entry of a waiting
/// call.
///
/// `begin` is given the run's root for every lifetime `'run`, so the
/// run's lifetime is fresh, and what it froze cannot leave it. It holds
/// no region of another run (`HoldsNoRegion`): a run freezes in its own
/// region. What it holds outlives `'outer`, so a paused run's frames do.
pub fn drive<'outer, O, S, B>(state: S, fuel: Fuel, begin: B) -> Driven<'outer, O, S>
where
    B: for<'run> FnOnce(Root<'run, 'outer>) -> Begun<O> + HoldsNoRegion + 'outer,
    S: Copy + 'static,
{
    let thread = thread();
    // SAFETY: no other borrow of the stacks is alive (`stacks`).
    let frames = unsafe { &mut *stacks_of(thread).as_ptr() }
        .spare
        .pop()
        .unwrap_or_default();
    let mut opened = Opened::new(
        thread,
        State::of(state),
        fuel,
        frames,
        PausedRegion::default(),
    );
    let root = Root {
        thread,
        run: PhantomData,
        within: PhantomData,
    };
    match begin(root).0 {
        Start::Done(value) => done(thread, value),
        Start::Waits(root) => go_on(&mut opened, root),
    }
}

/// `paused` taken up on this thread's stacks with the reply to its verb,
/// until it ends or waits again. Its frames and its region are moved in,
/// with nothing copied; where they were marked in a region a copy now
/// shares, each frame gives back to the start of its own region,
/// O(the frames).
pub fn take_up<'outer, T, S: Copy + 'static>(
    paused: Paused<'outer, T, S>,
    reply: Reply,
) -> Driven<'outer, T, S> {
    let Paused {
        mut frames,
        region,
        serial,
        root,
        state,
        fuel,
        ..
    } = paused;
    let region = region.into_inner();
    if region.marks_shared {
        give_back_to_start(&mut frames);
    }
    let thread = thread();
    let mut opened = Opened::new(thread, State::of(state), fuel, frames, region);
    // SAFETY: no other borrow of the stacks is alive (`stacks`).
    let stacks = unsafe { &mut *stacks_of(thread).as_ptr() };
    stacks.serial = stacks.serial.max(serial);
    stacks.reply = Some(reply);
    go_on(&mut opened, root)
}

/// The most frame stacks of runs that ended a thread keeps for the runs
/// that begin: as many as runs nest, in the common case.
const SPARE_STACKS: usize = 4;

/// A run opened on this thread's stacks, above the run in work if there
/// is one, with its frames and its region moved in, and those of the run
/// under it set aside. Dropped, even by a panic, it puts back what it set
/// aside, and the stacks are as it found them.
struct Opened {
    thread: NonNull<Thread>,
    nested: u32,
    fuel: Fuel,
    /// The state of the run under it.
    state: State,
    /// The frames of the run under it.
    frames: Vec<MaybeUninit<u8>>,
    /// The region of the run under it.
    region: Option<region::OpenRegion>,
    /// What the run in work froze before a copy was made of it, which its
    /// frames read: held while it runs.
    shared: Option<Rc<SharedRegion>>,
}

impl Opened {
    fn new(
        thread: NonNull<Thread>,
        state: State,
        fuel: Fuel,
        frames: Vec<MaybeUninit<u8>>,
        region: PausedRegion,
    ) -> Self {
        let state = swap_state(thread, state);
        // SAFETY: no other borrow of the stacks is alive (`stacks`).
        let stacks = unsafe { &mut *stacks_of(thread).as_ptr() };
        debug_assert!(stacks.waits.is_none() && stacks.reply.is_none() && stacks.stopped.is_none());
        if stacks.native_floor == 0 {
            stacks.native_floor = luminus_structures::native_floor();
        }
        let PausedRegion { own, shared, .. } = region;
        // SAFETY: no other reference to the regions is alive: no freeze
        // runs.
        let under = unsafe { &mut *region::region_of(thread) }.open(own);
        let opened = Opened {
            thread,
            nested: stacks.nested,
            fuel: stacks.fuel,
            state,
            frames: std::mem::replace(&mut stacks.frames, frames),
            region: Some(under),
            shared,
        };
        stacks.nested = 0;
        stacks.fuel = fuel;
        opened
    }

    /// The frames and the region of the run in work, which waits, moved
    /// out: O(1).
    fn pause(&mut self) -> (Vec<MaybeUninit<u8>>, PausedRegion) {
        // SAFETY: no other borrow of the stacks is alive (`stacks`).
        let stacks = unsafe { &mut *stacks_of(self.thread).as_ptr() };
        let frames = std::mem::take(&mut stacks.frames);
        // SAFETY: no other reference to the regions is alive: no frame
        // runs.
        let own = unsafe { &mut *region::region_of(self.thread) }.set_aside();
        let region = PausedRegion {
            own,
            shared: self.shared.take(),
            marks_shared: false,
        };
        (frames, region)
    }
}

impl Drop for Opened {
    fn drop(&mut self) {
        // SAFETY: no other borrow of the stacks is alive (`stacks`).
        let stacks = unsafe { &mut *stacks_of(self.thread).as_ptr() };
        let mut ended = std::mem::replace(&mut stacks.frames, std::mem::take(&mut self.frames));
        if ended.capacity() > 0 && stacks.spare.len() < SPARE_STACKS {
            ended.clear();
            stacks.spare.push(ended);
        }
        stacks.nested = self.nested;
        stacks.fuel = self.fuel;
        stacks.stopped = None;
        stacks.waits = None;
        stacks.reply = None;
        // SAFETY: no other reference to the regions is alive, and no
        // frame of the run that ends is left to read its region.
        let regions = unsafe { &mut *region::region_of(self.thread) };
        regions.close(self.region.take().expect("a region is closed once"));
        swap_state(self.thread, self.state);
    }
}

/// What the run in work on `thread` gives where its root ended: where it
/// was stopped on the way, as its driver ends it (`Region::spend`).
fn done<'outer, T, S: Copy + 'static>(thread: NonNull<Thread>, value: T) -> Driven<'outer, T, S> {
    // SAFETY: no other borrow of the stacks is alive (`stacks`).
    let stacks = unsafe { &*stacks_of(thread).as_ptr() };
    match stacks.stopped {
        Some(stopped) => ended(thread, stopped),
        None => Driven::Done(value, state_now(thread), stacks.fuel.left),
    }
}

/// The run in work on `thread`, ended by its driver as it was stopped.
fn ended<'outer, T, S: Copy + 'static>(
    thread: NonNull<Thread>,
    stopped: Stopped,
) -> Driven<'outer, T, S> {
    match stopped {
        Stopped::Spent => Driven::Spent(state_now(thread)),
        Stopped::Unlent => Driven::Unlent(state_now(thread)),
    }
}

/// Each frame of `frames` made to give back to the start of its region:
/// they were marked in a region now shared, and the region of the run
/// taken up holds only what was frozen since, by each frame and the
/// frames above it, the frames under it waiting on it. O(the frames).
fn give_back_to_start(frames: &mut [MaybeUninit<u8>]) {
    let mut end = frames.len();
    while end > 0 {
        let mut header = header_below(frames, end);
        header.region = RegionMark::START;
        // SAFETY: a header ends at `end`, written by `seal`.
        unsafe {
            frames
                .as_mut_ptr()
                .add(end - size_of::<Header>())
                .cast::<Header>()
                .write_unaligned(header);
        }
        end -= size_of::<Header>() + header.size;
    }
}

/// The header that ends at `end` of `frames`.
fn header_below(frames: &[MaybeUninit<u8>], end: usize) -> Header {
    assert!(end >= size_of::<Header>() && end <= frames.len());
    // SAFETY: a header ends at `end`, written by `seal`.
    unsafe {
        frames
            .as_ptr()
            .add(end - size_of::<Header>())
            .cast::<Header>()
            .read_unaligned()
    }
}

impl RunStacks {
    const fn new() -> Self {
        RunStacks {
            frames: Vec::new(),
            spare: Vec::new(),
            nested: 0,
            native_floor: 0,
            waits: None,
            reply: None,
            result: Vec::new(),
            result_of: None,
            serial: 0,
            fuel: Fuel::calls(0),
            stopped: None,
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
                region: mark.region,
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
        header_below(&self.frames, end)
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
            Run::<'run, 'frame>::new(thread).ended::<C::Return>(header.region);
            stacks.put(header.serial, value);
            true
        }
    }
}

/// Drives the run in work from its frame on top until its root ends, or
/// a frame waits on a verb: then its frames and its region are moved out
/// into the run paused.
fn go_on<'outer, T, S: Copy + 'static>(
    opened: &mut Opened,
    root: Waiting<T>,
) -> Driven<'outer, T, S> {
    let thread = opened.thread;
    let stacks = stacks_of(thread);
    loop {
        // SAFETY: no other borrow of the stacks is alive between resumes.
        let state = unsafe { &mut *stacks.as_ptr() };
        if let Some(stopped) = state.stopped {
            return ended(thread, stopped);
        }
        if let Some(verb) = state.waits.take() {
            let (serial, fuel) = (state.serial, state.fuel);
            let (frames, region) = opened.pause();
            let paused = Paused {
                frames,
                region: Cell::new(region),
                serial,
                root,
                state: state_now(thread),
                fuel,
                outer: PhantomData,
                thread: PhantomData,
            };
            return Driven::Waits(verb, paused);
        }
        if state.frames.is_empty() {
            let value = taken(Run::new(thread), root);
            return done(thread, value);
        }
        let top = state.frames.len();
        let header = state.header_below(top);
        let at = top - size_of::<Header>() - header.size;
        // SAFETY: the header on top was written for the frame under it.
        unsafe { (header.resume)(thread, at) };
    }
}
