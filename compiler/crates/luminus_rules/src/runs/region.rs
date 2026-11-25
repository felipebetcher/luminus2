//! The region of a run: where what a frame keeps across an `.await` is
//! frozen.
//!
//! Between two `.await`s a waiting function is plain Rust: a `Vec`, a
//! map, anything. Across an `.await` a frame keeps only `Copy` values,
//! and what is not one is frozen first: `region.freeze(&items)` copies
//! the items into the region of the run and gives `&'run [T]`. A shared
//! reference to data that never changes is `Copy`, so the frame stays
//! `Copy`, and the copies of a paused run that a trial takes up share the
//! frozen data with no copy. A value that is not `Copy` (a polynomial, a
//! map) is moved in whole (`own`) and dropped with its room. A list or a
//! map changed across many waits is a persistent one (`runs/frozen.rs`).
//!
//! `'run` is fresh for each run: `drive` hands its `begin` a
//! `Root<'run, 'kept>` for every `'run` (`for<'run>`), so no caller can
//! choose it. The writer reaches the region through a value the driver
//! built for the run from its root (the checker's `Reader`), whose type
//! carries `Region<'run>`. What rustc then refuses:
//!
//! - Frozen data returned from a run: `begin` gives `Begun<O>`, and `O`
//!   is chosen outside the binder of `'run`, so it cannot name it.
//! - Frozen data stored where it outlives the run (in what rules share, in
//!   a local of the driver): that wants `'run` to outlive a lifetime
//!   chosen outside its binder.
//! - Frozen data with a lifetime of the writer's (`&'w [T]`,
//!   `&'static [T]`): `'run` outlives neither.
//! - A region handed to another run: `Region` is not `HoldsNoRegion`, and
//!   `begin` is, so a run's root cannot capture another run's region.
//! - A cell frozen: `freeze` wants `Shareable`, so the copies of a paused
//!   run cannot see each other's changes through what they share.
//! - A value owned with a borrow in it: `own` wants `'static`, so a drop
//!   reads nothing of the region.
//!
//! What a call froze is given back where it ends, if its result holds no
//! borrow (`gives_back.rs`): the region goes back to where it stood when
//! the call began (`RegionMark`), its chunks kept for what is frozen next
//! and the values it owned since dropped, the last first. So the region
//! of a run holds what its calls in progress froze, and what the calls
//! that returned a borrow left to their callers.
//!
//! A run's region is empty until it freezes something. It is a list of
//! chunks, each twice the one before, filled from the start; a chunk
//! never moves, so a slice frozen in it stays where it is. Where the run
//! ends, its chunks are kept for the runs that follow on the thread.
//! Where it pauses, its region is set aside whole into the paused run
//! (`PausedRegion`), with nothing copied, and put back where it is taken
//! up: so a call that began before the pause gives back what it froze
//! where it ends after it, and a run that pauses at every step holds what
//! its calls in progress froze, not what each part of it froze. A nested
//! run has a region of its own, and the one under it is put back where it
//! ends.
//!
//! A copy of a paused run (a trial) reads what the run froze before the
//! copy, and so does the run: the chunks of its region are then shared,
//! never written again by either (`SharedRegion`), and each freezes into
//! a region of its own from there. Their frames were marked in the
//! shared chunks, so each frame taken up gives back to the start of the
//! region it was taken up into, which holds only what it and the frames
//! above it froze since (`PausedRegion::marks_shared`). The shared chunks
//! are freed with the last run that reads them.
//!
//! The safety of the module stands on these facts:
//!
//! - A chunk is allocated once and freed either with the thread, or with
//!   the paused run or the last copy that holds it; no chunk a run froze
//!   into is freed or reused while a frame of it may read it: a run in
//!   work holds its region and its shared chunks (`Opened`), and a paused
//!   one in itself.
//! - What is frozen is never written again: each freeze writes past the
//!   top of the chunk in use, which only the run that holds it freezes
//!   into, and a `FrozenArray` writes past the items written in its room,
//!   which no array reads. What is owned is dropped once: where its room
//!   is given back, where the region closes, or with the last run that
//!   holds it.
//! - Room is given back only above a call's mark, once the call ended
//!   with a result that holds no borrow, so nothing frozen there is read
//!   again (`gives_back.rs`); a frame marked in chunks now shared gives
//!   back to the start of its own region, which holds only what it and
//!   the frames above it froze since it was taken up.
//! - A `Region<'run>` is used only on its thread while its run is the one
//!   in work: it is neither `Send` nor `Sync`, a run's root cannot capture
//!   another's (`HoldsNoRegion`), and a paused run's regions are only in
//!   its frames' bytes, which run only once taken up.
//!
//! Time: O(the items) to freeze, and O(1) amortized for a chunk; O(1) to
//! give back, and O(the chunks and values) where a call froze past its
//! chunk or owned values; O(1) to set a region aside at a pause and put
//! it back. Space: what the calls in progress froze, in chunks at most
//! twice its size, the run paused or not; and what a run froze before a
//! copy was made of it, until the last copy ends.

use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};
use std::cell::Cell;
use std::marker::PhantomData;
use std::mem::{align_of, size_of, size_of_val};
use std::ptr::NonNull;
use std::rc::Rc;

use luminus_structures::{Kept, Shareable};

use super::{Thread, thread};

/// The bytes of the first chunk of a region; each chunk after holds
/// twice as many. Where items are placed, never what they are.
const FIRST_CHUNK: usize = 128;

/// The alignment of a chunk, the most an item frozen may want.
const ALIGNMENT: usize = 16;

/// The region of the run of lifetime `'run`: where what its frames keep
/// across an `.await` is frozen. The driver gives it, from the run's
/// root; no writer can make one, nor choose `'run`.
#[derive(Clone, Copy)]
pub struct Region<'run> {
    /// The stacks, the state and the regions of the thread the run is
    /// on, as `Run` holds them. A pointer, so neither `Send` nor `Sync`.
    thread: NonNull<Thread>,
    run: PhantomData<fn(&'run ()) -> &'run ()>,
}

// SAFETY: as `Run`'s: a `Region` reaches the region of the run in work on
// its thread, and what it froze is never written again.
unsafe impl Shareable for Region<'_> {}

impl std::fmt::Debug for Region<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("Region")
    }
}

/// What holds no region of a run: what a run's root may capture, so a
/// nested run freezes in its own region and in no other. A region frozen
/// into from a run it is not the region of would be given back, or
/// set aside with a paused run, by a run that does not read it.
#[diagnostic::on_unimplemented(
    message = "a region cannot be handed to a nested run: `{Self}` holds a `Region`",
    note = "a nested run freezes in its own region, which its root gives; copy the items into the call"
)]
pub auto trait HoldsNoRegion {}

impl !HoldsNoRegion for Region<'_> {}

/// What a `Kept` boxes is a `dyn Any`, which is `'static`, and no region
/// is: so a `Kept` holds none, though its boxes hide their types.
impl HoldsNoRegion for Kept {}

impl<'run> Region<'run> {
    pub(super) fn new(thread: NonNull<Thread>) -> Self {
        Region {
            thread,
            run: PhantomData,
        }
    }

    /// `items`, frozen for the rest of the run.
    #[inline]
    pub fn freeze<T: Copy + Shareable>(self, items: &[T]) -> &'run [T] {
        let place = self.room::<T>(items.len());
        // SAFETY: `room` gives room for `items.len()` values of `T`,
        // aligned, that no other slice reaches.
        unsafe {
            std::ptr::copy_nonoverlapping(items.as_ptr(), place.as_ptr(), items.len());
            std::slice::from_raw_parts(place.as_ptr(), items.len())
        }
    }

    /// `value`, frozen for the rest of the run.
    #[inline]
    pub fn keep<T: Copy + Shareable>(self, value: T) -> &'run T {
        &self.freeze(std::slice::from_ref(&value))[0]
    }

    /// `value`, frozen for the rest of the run, or until the call that
    /// froze it gives back what it froze: a value that is not `Copy` (a
    /// polynomial, a map), kept across an `.await` by its reference. It
    /// is dropped with the region; it reads nothing of the run
    /// (`'static`), and no cell (`Shareable`), so the copies of a paused
    /// run that read it see one value.
    #[inline]
    pub fn own<T: Shareable + 'static>(self, value: T) -> &'run T {
        // SAFETY: the region of the run in work is reached alone, and
        // this runs no frame.
        let at = unsafe { &mut *region_of(self.thread) }.mark();
        if size_of::<T>() == 0 {
            // A value of no bytes takes one, so the next one's mark is
            // past it.
            let _ = self.room::<u8>(1);
        }
        let place = self.room::<T>(1);
        // SAFETY: `room` gives room for one `T`, aligned, that no other
        // reference reaches; the region drops it once, where its room is
        // given back (`drop_owned`), and no reference to it is read then.
        unsafe {
            place.as_ptr().write(value);
            if std::mem::needs_drop::<T>() {
                let region = &mut *region_of(self.thread);
                region.chunks.owned.push(OwnedValue {
                    at,
                    value: place.cast(),
                    drop: drop_value::<T>,
                });
                region.chunks.owned_top = at.0 + 1;
            }
            &*place.as_ptr()
        }
    }

    /// The items of `items` but the one at `at`, frozen.
    ///
    /// # Panics
    ///
    /// Where `at` is not an index of `items`.
    pub fn without<T: Copy + Shareable>(self, items: &[T], at: usize) -> &'run [T] {
        let mut left = items.to_vec();
        left.remove(at);
        self.freeze(&left)
    }

    /// The items of `items`, then `item`, frozen. Where `items` is the
    /// last the run froze, `item` is written in place after it: so a list
    /// that grows across waits, with nothing frozen between, costs O(1)
    /// for each item, and O(the list) where something was.
    #[inline]
    pub fn with<T: Copy + Shareable>(self, items: &'run [T], item: T) -> &'run [T] {
        // SAFETY: the region of the run in work is reached alone, and
        // this runs no frame.
        let region = unsafe { &mut *region_of(self.thread) };
        if let Some(start) =
            region.after_top(items.as_ptr().cast(), size_of_val(items), size_of::<T>())
        {
            let start = start.cast::<T>();
            // SAFETY: `after_top` made room for one more `T` right after
            // the items, which no slice reached, and gives their start
            // from the chunk's own pointer, which reaches the room.
            return unsafe {
                start.add(items.len()).write(item);
                std::slice::from_raw_parts(start.as_ptr(), items.len() + 1)
            };
        }
        let place = self.room::<T>(items.len() + 1);
        // SAFETY: `room` gives room for `items.len() + 1` values of `T`,
        // aligned, that no other slice reaches.
        unsafe {
            std::ptr::copy_nonoverlapping(items.as_ptr(), place.as_ptr(), items.len());
            place.add(items.len()).write(item);
            std::slice::from_raw_parts(place.as_ptr(), items.len() + 1)
        }
    }

    /// The items `items` gives, frozen, each written in place after the
    /// one before: O(the items), where `items` freezes nothing between.
    pub fn freeze_each<T: Copy + Shareable>(self, items: impl IntoIterator<Item = T>) -> &'run [T] {
        items
            .into_iter()
            .fold(&[][..], |frozen, item| self.with(frozen, item))
    }

    /// The items of `first`, then those of `second`, frozen.
    pub fn joined<T: Copy + Shareable>(self, first: &[T], second: &[T]) -> &'run [T] {
        self.freeze(&[first, second].concat())
    }

    /// `steps` of the run's fuel spent on work (a node evaluated, a head
    /// opened, a product of large numbers): past the fuel, the run is
    /// spent, and
    /// its driver ends it at its next waiting call or where it ends,
    /// whatever it does with the error.
    ///
    /// # Errors
    ///
    /// `Spent` where the fuel left is less than `steps`.
    #[inline]
    pub fn spend(self, steps: u64) -> Result<(), Spent> {
        // SAFETY: no other borrow of the stacks is alive: this runs no
        // frame.
        let stacks = unsafe { &mut *super::stacks_of(self.thread).as_ptr() };
        match stacks.fuel.left.checked_sub(steps) {
            Some(left) => {
                stacks.fuel.left = left;
                Ok(())
            }
            None => {
                stacks.fuel.left = 0;
                stacks.stopped = Some(super::Stopped::Spent);
                Err(Spent)
            }
        }
    }

    /// `change` given the state of the run, as `Run::state` gives it.
    ///
    /// # Panics
    ///
    /// As `Run::state`.
    #[inline]
    pub fn state<S: Copy + 'static, R>(self, change: impl FnOnce(&mut S) -> R) -> R {
        super::Run::new(self.thread).state(change)
    }

    /// Room for `count` values of `T`, aligned, in the region of the run
    /// in work on this thread.
    #[inline]
    pub(super) fn room<T>(self, count: usize) -> NonNull<T> {
        const {
            assert!(
                align_of::<T>() <= ALIGNMENT,
                "an item frozen is aligned to 16 at most"
            );
        };
        let bytes = size_of::<T>()
            .checked_mul(count)
            .expect("the items frozen fit the memory");
        if bytes == 0 {
            return NonNull::dangling();
        }
        // SAFETY: the region of the run in work is reached alone: no
        // other reference to it is alive while this one runs, which runs
        // no frame.
        let region = unsafe { &mut *region_of(self.thread) };
        region.room(bytes, align_of::<T>()).cast()
    }
}

/// What reads in a run, carrying the run's region: through it a waiting
/// function freezes what it keeps across an `.await`, as
/// `self.freeze(&items)`. The checker's reader, and what holds one.
pub trait InRun<'run>: Copy {
    /// The region of the run.
    fn region(self) -> Region<'run>;

    /// `items`, frozen for the rest of the run (`Region::freeze`).
    fn freeze<T: Copy + Shareable>(self, items: &[T]) -> &'run [T] {
        self.region().freeze(items)
    }

    /// `value`, frozen for the rest of the run (`Region::keep`).
    fn keep<T: Copy + Shareable>(self, value: T) -> &'run T {
        self.region().keep(value)
    }

    /// `value`, a value that is not `Copy`, frozen for the rest of the
    /// run (`Region::own`).
    fn own<T: Shareable + 'static>(self, value: T) -> &'run T {
        self.region().own(value)
    }

    /// The items of `items` but the one at `at`, frozen
    /// (`Region::without`).
    fn without<T: Copy + Shareable>(self, items: &[T], at: usize) -> &'run [T] {
        self.region().without(items, at)
    }

    /// The items `items` gives, frozen (`Region::freeze_each`).
    fn freeze_each<T: Copy + Shareable>(self, items: impl IntoIterator<Item = T>) -> &'run [T] {
        self.region().freeze_each(items)
    }

    /// The items of `first`, then those of `second`, frozen
    /// (`Region::joined`).
    fn joined<T: Copy + Shareable>(self, first: &[T], second: &[T]) -> &'run [T] {
        self.region().joined(first, second)
    }

    /// The items of `items`, then `item`, frozen (`Region::with`).
    fn with<T: Copy + Shareable>(self, items: &'run [T], item: T) -> &'run [T] {
        self.region().with(items, item)
    }
}

impl<'run> InRun<'run> for Region<'run> {
    fn region(self) -> Region<'run> {
        self
    }
}

/// A list frozen in a run's region one item at a time, the last first:
/// what a frame grows across waits while other things are frozen
/// between, where `with` would copy the slice each time. Each item is a
/// link frozen once, so a push is O(1) and the chain is O(its items).
pub struct Chain<'run, T> {
    last: Option<&'run Link<'run, T>>,
}

/// An item of a chain, and the chain before it.
struct Link<'run, T> {
    item: T,
    before: Chain<'run, T>,
}

impl<T> Clone for Chain<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Chain<'_, T> {}

impl<T: Copy> Clone for Link<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: Copy> Copy for Link<'_, T> {}

impl<'run, T: Copy + Shareable> Chain<'run, T> {
    /// The chain of no item.
    pub const EMPTY: Self = Chain { last: None };

    /// This chain, then `item`, frozen where `run` reads.
    pub fn with(self, run: impl InRun<'run>, item: T) -> Self {
        Chain {
            last: Some(run.keep(Link { item, before: self })),
        }
    }

    /// This chain, then each of `items` in order, frozen where `run`
    /// reads.
    pub fn extended(self, run: impl InRun<'run>, items: &[T]) -> Self {
        items
            .iter()
            .fold(self, |chain, &item| chain.with(run, item))
    }

    /// The last item, and the chain before it; none for the chain of no
    /// item.
    pub fn pop(self) -> Option<(T, Self)> {
        self.last.map(|link| (link.item, link.before))
    }

    /// The items, the last first.
    pub fn last_first(self) -> impl Iterator<Item = T> + 'run {
        let mut at = self.last;
        std::iter::from_fn(move || {
            let link = at?;
            at = link.before.last;
            Some(link.item)
        })
    }
}

/// The fuel of a run is spent: its driver ends it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Spent;

/// The regions of a thread: the region of the run in work, the chunks of
/// runs that ended, kept for the runs that follow, and the measure.
pub(crate) struct Regions {
    /// The region of the run in work.
    chunks: Chunks,
    /// The bytes of its chunks before the last, and where the last ends:
    /// read off its chunks where it is put in work (`put`).
    below: usize,
    end: usize,
    /// Chunks of runs that ended, and given back, for the runs that
    /// follow: one is taken where it is the size wanted, so a small run
    /// never holds a chunk a large one grew.
    spare: Vec<Chunk>,
    /// What the regions of this thread held, for the measure.
    pub(crate) measure: RegionMeasure,
    /// The bytes the run in work froze since it was opened or taken up,
    /// and the most bytes of chunks it held at once.
    frozen: usize,
    peak: usize,
}

/// A region: its chunks, the last of them filled up to `top`, and the
/// values it owns. The region of the run in work, or one set aside, a
/// paused run's or the run's under one opened, moved whole. Dropped, it
/// drops the values it owns and frees its chunks.
#[derive(Default)]
pub(crate) struct Chunks {
    list: Vec<Chunk>,
    top: usize,
    /// The values frozen with `own`, in the order frozen, each dropped
    /// where its room is given back; and one past where the last of them
    /// was frozen, 0 for none.
    owned: Vec<OwnedValue>,
    owned_top: u64,
}

impl Chunks {
    const EMPTY: Chunks = Chunks {
        list: Vec::new(),
        top: 0,
        owned: Vec::new(),
        owned_top: 0,
    };
}

impl Drop for Chunks {
    fn drop(&mut self) {
        if !self.owned.is_empty() {
            drop_owned(self.owned.drain(..));
        }
        if !self.list.is_empty() {
            for chunk in self.list.drain(..) {
                held_less(chunk.bytes);
                chunk.free();
            }
        }
    }
}

/// The region of a paused run: its own, set aside whole where it paused,
/// and the chunks it shares with its copies.
#[derive(Default)]
pub(crate) struct PausedRegion {
    /// The region its frames freeze into.
    pub(crate) own: Chunks,
    /// What it froze before a copy was made of it.
    pub(crate) shared: Option<Rc<SharedRegion>>,
    /// Whether its frames were marked in chunks now shared: taken up,
    /// each gives back to the start of its own region.
    pub(crate) marks_shared: bool,
}

impl PausedRegion {
    /// The region of a copy of the paused run that holds this one: what
    /// the run froze is shared by both from here, and each freezes into a
    /// region of its own. O(1).
    pub(crate) fn copy(&mut self) -> PausedRegion {
        if !self.own.list.is_empty() {
            let own = std::mem::take(&mut self.own);
            self.shared = Some(Rc::new(SharedRegion {
                chunks: own,
                under: self.shared.take(),
            }));
            self.marks_shared = true;
        }
        PausedRegion {
            own: Chunks::EMPTY,
            shared: self.shared.clone(),
            marks_shared: self.marks_shared,
        }
    }
}

/// Chunks that a paused run and its copies read, which none writes
/// again, and the chunks shared before them: freed with the last that
/// holds them.
pub(crate) struct SharedRegion {
    #[expect(
        dead_code,
        reason = "held to be dropped with the last run that reads it"
    )]
    chunks: Chunks,
    under: Option<Rc<SharedRegion>>,
}

impl Drop for SharedRegion {
    /// The chunks shared before, freed one link at a time, so a long
    /// chain takes no depth of the native stack.
    fn drop(&mut self) {
        let mut under = self.under.take();
        while let Some(link) = under {
            match Rc::try_unwrap(link) {
                Ok(mut link) => under = link.under.take(),
                Err(_) => break,
            }
        }
    }
}

/// Where a region stood: its chunks, above 32 bits, and the top of the
/// last, below; one word, so the marks of later places are larger. Given
/// back to it, what was frozen since is freed.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RegionMark(u64);

impl RegionMark {
    /// Where a region opened or taken up stands: given back to it, all it
    /// froze is freed.
    pub(crate) const START: RegionMark = RegionMark(0);

    fn chunks(self) -> usize {
        (self.0 >> 32) as usize
    }

    fn top(self) -> usize {
        self.0 as u32 as usize
    }
}

/// A value the region owns: where the region stood when it was frozen,
/// where it is, and how to drop it.
struct OwnedValue {
    at: RegionMark,
    value: NonNull<u8>,
    drop: unsafe fn(NonNull<u8>),
}

/// Drops the `T` at `value`.
///
/// # Safety
///
/// `value` holds a `T` that is dropped nowhere else, and is read no more.
unsafe fn drop_value<T>(value: NonNull<u8>) {
    // SAFETY: as the function's.
    unsafe { std::ptr::drop_in_place(value.cast::<T>().as_ptr()) }
}

/// Drops `owned`, the last first: a value frozen later may read one
/// frozen before, never the reverse.
fn drop_owned(owned: impl DoubleEndedIterator<Item = OwnedValue>) {
    for value in owned.rev() {
        // SAFETY: each value is in the list once, and is read no more:
        // its room is given back.
        unsafe { (value.drop)(value.value) }
    }
}

/// Room filled from the start, freed with whoever holds it.
struct Chunk {
    start: NonNull<u8>,
    bytes: usize,
}

impl Chunk {
    fn new(bytes: usize) -> Chunk {
        let layout = Layout::from_size_align(bytes, ALIGNMENT).expect("a chunk's layout");
        // SAFETY: the layout has a size, at least `FIRST_CHUNK`.
        let start =
            NonNull::new(unsafe { alloc(layout) }).unwrap_or_else(|| handle_alloc_error(layout));
        Chunk { start, bytes }
    }

    fn free(self) {
        let layout = Layout::from_size_align(self.bytes, ALIGNMENT).expect("a chunk's layout");
        // SAFETY: the chunk was allocated with this layout (`new`), and
        // the values in it that need a drop were dropped (`drop_owned`).
        unsafe { dealloc(self.start.as_ptr(), layout) }
    }
}

/// The bytes of chunks the regions of a thread hold, in work, set aside
/// or shared, and the most since the measure last read it; a spare chunk
/// is not held. Apart from the regions, so a region dropped anywhere
/// counts what it frees.
pub(crate) struct HeldBytes {
    now: Cell<u64>,
    most: Cell<u64>,
}

impl HeldBytes {
    pub(crate) const fn new() -> HeldBytes {
        HeldBytes {
            now: Cell::new(0),
            most: Cell::new(0),
        }
    }
}

/// A chunk of `bytes` taken into a region.
fn held_more(bytes: usize) {
    super::THREAD.with(|thread| {
        let held = &thread.held;
        let now = held.now.get() + bytes as u64;
        held.now.set(now);
        held.most.set(held.most.get().max(now));
    });
}

/// A chunk of `bytes` given back to the spare ones, or freed. Where the
/// thread's count is gone, as the thread ends, nothing is counted.
fn held_less(bytes: usize) {
    let _ = super::THREAD.try_with(|thread| {
        thread.held.now.set(thread.held.now.get() - bytes as u64);
    });
}

/// What the regions of a thread held: read and reset by the measure.
#[derive(Clone, Copy, Debug)]
pub struct RegionMeasure {
    /// Parts of runs, from where they are opened or taken up to where
    /// they end or pause.
    pub parts: u64,
    /// Those that froze something.
    pub parts_with_region: u64,
    /// The bytes they froze, in all, and the most one froze.
    pub bytes: u64,
    pub most_bytes: u64,
    /// The most bytes of chunks one part held at once, and how many
    /// parts held each most, by `held_bucket`.
    pub most_part_held: u64,
    pub part_held: [u64; HELD_BUCKETS],
    /// The most bytes of chunks held at once by the regions of the
    /// thread, of runs in work, paused or copied, since the measure was
    /// last read.
    pub most_held: u64,
}

impl Default for RegionMeasure {
    fn default() -> Self {
        Regions::new().measure
    }
}

/// The buckets of the most bytes a part held: four for each power of two.
pub const HELD_BUCKETS: usize = 4 * 48 + 1;

/// The bucket of a part that held at most `bytes` at once: 0 for none,
/// and four for each power of two, by the two bits after the first.
#[must_use]
pub fn held_bucket(bytes: u64) -> usize {
    if bytes == 0 {
        return 0;
    }
    let power = 63 - bytes.leading_zeros();
    let quarter = if power >= 2 {
        (bytes >> (power - 2)) & 3
    } else {
        (bytes << (2 - power)) & 3
    };
    (1 + 4 * power as usize + quarter as usize).min(HELD_BUCKETS - 1)
}

/// The fewest bytes a part in `bucket` held (`held_bucket`).
#[must_use]
pub fn held_of_bucket(bucket: usize) -> u64 {
    if bucket == 0 {
        return 0;
    }
    let power = (bucket - 1) / 4;
    let quarter = ((bucket - 1) % 4) as u64;
    ((4 + quarter) << power) >> 2
}

/// The measure of this thread's regions since it was last read.
#[must_use]
pub fn region_measure() -> RegionMeasure {
    // SAFETY: no other reference to the regions is alive: no freeze runs.
    let mut measure = std::mem::take(unsafe { &mut (*region_of(thread())).measure });
    measure.most_held =
        super::THREAD.with(|thread| thread.held.most.replace(thread.held.now.get()));
    measure
}

impl Regions {
    pub(crate) const fn new() -> Self {
        Regions {
            chunks: Chunks::EMPTY,
            below: 0,
            end: 0,
            spare: Vec::new(),
            measure: RegionMeasure {
                parts: 0,
                parts_with_region: 0,
                bytes: 0,
                most_bytes: 0,
                most_part_held: 0,
                part_held: [0; HELD_BUCKETS],
                most_held: 0,
            },
            frozen: 0,
            peak: 0,
        }
    }

    #[inline]
    fn room(&mut self, bytes: usize, align: usize) -> NonNull<u8> {
        let chunks = &mut self.chunks;
        let at = chunks.top.next_multiple_of(align);
        if at + bytes > self.end {
            return self.room_in_new_chunk(bytes);
        }
        chunks.top = at + bytes;
        self.frozen += bytes;
        // SAFETY: `at` is within the last chunk, whose start is aligned to
        // `ALIGNMENT`, and `top` and `end` count from it.
        unsafe { chunks.list.last().expect("a chunk").start.add(at) }
    }

    /// Where items of `bytes` bytes at `end - bytes` end at the top of
    /// the last chunk, and it has `more` bytes past them: the top moved
    /// past those, and the start of the items from the chunk's pointer.
    /// None for any other items, and for none (`bytes` 0): items that
    /// end at the top of a chunk with something below the top are in it.
    #[inline]
    fn after_top(&mut self, start: *const u8, bytes: usize, more: usize) -> Option<NonNull<u8>> {
        let chunks = &mut self.chunks;
        let chunk = chunks.list.last()?;
        if bytes == 0 || more == 0 || chunks.top + more > self.end {
            return None;
        }
        let base = chunk.start.as_ptr() as usize;
        if start as usize + bytes != base + chunks.top || (start as usize) < base {
            return None;
        }
        let offset = start as usize - base;
        chunks.top += more;
        self.frozen += more;
        // SAFETY: `offset` is within the chunk: the items are in it.
        Some(unsafe { chunk.start.add(offset) })
    }

    #[cold]
    fn room_in_new_chunk(&mut self, bytes: usize) -> NonNull<u8> {
        let chunks = &mut self.chunks;
        let wanted = chunks
            .list
            .last()
            .map_or(FIRST_CHUNK, |chunk| chunk.bytes * 2)
            .max(bytes.next_power_of_two());
        let chunk = match self.spare.iter().rposition(|chunk| chunk.bytes == wanted) {
            Some(index) => self.spare.swap_remove(index),
            None => Chunk::new(wanted),
        };
        held_more(chunk.bytes);
        self.below += self.end;
        self.peak = self.peak.max(self.below + chunk.bytes);
        self.end = chunk.bytes;
        chunks.top = bytes;
        self.frozen += bytes;
        let start = chunk.start;
        chunks.list.push(chunk);
        start
    }

    /// The bytes the region of the run in work holds, and the values it
    /// owns.
    pub(crate) fn in_use(&self) -> (usize, usize) {
        (self.below + self.chunks.top, self.chunks.owned.len())
    }

    /// Where the region of the run in work stands.
    #[inline]
    pub(crate) fn mark(&self) -> RegionMark {
        RegionMark(((self.chunks.list.len() as u64) << 32) | self.chunks.top as u64)
    }

    /// Gives back what the run in work froze since `mark`: its values
    /// dropped, its chunks kept for what is frozen next.
    ///
    /// # Safety
    ///
    /// `mark` was taken of this region, after what is still read and
    /// before what is given back, and nothing frozen since is read again.
    #[inline]
    pub(crate) unsafe fn give_back(&mut self, mark: RegionMark) {
        let chunks = &mut self.chunks;
        if mark.chunks() == chunks.list.len() && chunks.owned_top <= mark.0 {
            chunks.top = mark.top();
            return;
        }
        self.give_back_far(mark);
    }

    /// `give_back` past the last chunk or past a value owned.
    #[cold]
    fn give_back_far(&mut self, mark: RegionMark) {
        let Regions {
            chunks,
            spare,
            below,
            end,
            ..
        } = self;
        let kept = chunks.owned.partition_point(|value| value.at.0 < mark.0);
        drop_owned(chunks.owned.drain(kept..));
        chunks.owned_top = chunks.owned.last().map_or(0, |value| value.at.0 + 1);
        while chunks.list.len() > mark.chunks() {
            let chunk = chunks.list.pop().expect("a chunk above the mark");
            held_less(chunk.bytes);
            spare.push(chunk);
            if let Some(last) = chunks.list.last() {
                *below -= last.bytes;
            }
        }
        match chunks.list.last() {
            Some(last) => {
                *end = last.bytes;
                chunks.top = mark.top();
            }
            None => {
                *below = 0;
                *end = 0;
                chunks.top = 0;
            }
        }
    }

    /// `region` made the region of a run opened or taken up above the run
    /// in work: the region of that one, set aside, to put back where the
    /// run ends or pauses (`close`).
    pub(crate) fn open(&mut self, region: Chunks) -> OpenRegion {
        let under = OpenRegion {
            chunks: self.set_aside(),
            frozen: self.frozen,
            peak: self.peak,
        };
        self.put(region);
        self.frozen = 0;
        self.peak = self.below + self.end;
        under
    }

    /// The region of the run in work, set aside whole where it pauses:
    /// its frames read what they froze there until it is dropped. O(1).
    pub(crate) fn set_aside(&mut self) -> Chunks {
        self.below = 0;
        self.end = 0;
        std::mem::take(&mut self.chunks)
    }

    /// `region` made the region in work, where none is: O(its chunks).
    fn put(&mut self, region: Chunks) {
        debug_assert!(self.chunks.list.is_empty() && self.chunks.owned.is_empty());
        if let Some(last) = region.list.last() {
            self.end = last.bytes;
            self.below = region.list.iter().map(|chunk| chunk.bytes).sum::<usize>() - last.bytes;
        }
        self.chunks = region;
    }

    /// Ends the region of the run in work, its values dropped and its
    /// chunks kept for the runs that follow, and puts back the region
    /// under it.
    pub(crate) fn close(&mut self, under: OpenRegion) {
        self.count_part();
        let mut ended = self.set_aside();
        if !ended.owned.is_empty() {
            drop_owned(ended.owned.drain(..));
        }
        for chunk in ended.list.drain(..) {
            held_less(chunk.bytes);
            self.spare.push(chunk);
        }
        self.put(under.chunks);
        self.frozen = under.frozen;
        self.peak = under.peak;
    }

    fn count_part(&mut self) {
        let peak = self.peak;
        let measure = &mut self.measure;
        measure.parts += 1;
        measure.most_part_held = measure.most_part_held.max(peak as u64);
        measure.part_held[held_bucket(peak as u64)] += 1;
        if self.frozen > 0 {
            measure.parts_with_region += 1;
            measure.bytes += self.frozen as u64;
            measure.most_bytes = measure.most_bytes.max(self.frozen as u64);
        }
    }
}

impl Drop for Regions {
    fn drop(&mut self) {
        for chunk in self.spare.drain(..) {
            chunk.free();
        }
    }
}

/// The region of the run under one opened, kept aside while it runs,
/// with what the measure counts of its part.
pub(crate) struct OpenRegion {
    chunks: Chunks,
    frozen: usize,
    peak: usize,
}

#[inline]
pub(super) fn region_of(thread: NonNull<Thread>) -> *mut Regions {
    // SAFETY: as `stacks_of`.
    unsafe { thread.as_ref() }.regions.get()
}
