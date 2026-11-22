//! The region of a run: where what a frame keeps across an `.await` is
//! frozen.
//!
//! Between two `.await`s a waiting function is plain Rust: a `Vec`, a
//! map, anything. Across an `.await` a frame keeps only `Copy` values,
//! and what is not one is frozen first: `region.freeze(&items)` copies
//! the items into the region of the run and gives `&'run [T]`. A shared
//! reference to data that never changes is `Copy`, so the frame stays
//! `Copy`, and the copies of a paused run that a trial takes up share the
//! frozen data with no copy.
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
//! - A region handed to another run: `Region` is not `HoldsNoValues`, and
//!   `begin` is, so a run's root cannot capture another run's region.
//! - A cell frozen: `freeze` wants `Shareable`, so the copies of a paused
//!   run cannot see each other's changes through what they share.
//!
//! A run's region is empty until it freezes something. It is a list of
//! chunks, each twice the one before, filled from the start; a chunk
//! never moves, so a slice frozen in it stays where it is. Where the run
//! ends, its chunks are kept for the runs that follow on the thread.
//! Where it pauses, its chunks move into the `Kept` the run is saved in,
//! which frees them when it is dropped, and the run taken up freezes into
//! a region of its own: so the frames of a paused run, and of each copy
//! taken up, read their frozen data where it was written. A nested run
//! has a region of its own, and the one under it is put back where it
//! ends.
//!
//! The safety of the module stands on these facts:
//!
//! - A chunk is allocated once and freed either with the thread, or with
//!   the `Kept` it moved into; no chunk a run froze into is freed or
//!   reused while `'run` lasts: `'run` is within the run, which ends
//!   before its chunks are reused (`Opened`), or within `'kept`, where
//!   its chunks moved into the `Kept` (`drive`).
//! - What is frozen is `Copy`, so it needs no drop, and is never written
//!   again: each freeze writes past the top of the chunk in use.
//! - A `Region<'run>` is used only on its thread while its run is the one
//!   in work: it is neither `Send` nor `Sync`, a run's root cannot capture
//!   another's (`HoldsNoValues`), and a paused run's regions are only in
//!   its frames' bytes, which run only once taken up.
//!
//! Time: O(the items) to freeze, and O(1) amortized for a chunk. Space:
//! the items frozen by the runs in work, in chunks at most twice their
//! size; a paused run's chunks, until its `Kept` is dropped.

use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};
use std::marker::PhantomData;
use std::mem::{align_of, size_of, size_of_val};
use std::ptr::NonNull;

use luminus_structures::{Boxed, Kept, Shareable};

use super::{HoldsNoValues, Thread, thread};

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
    run: PhantomData<fn(&'run ()) -> &'run ()>,
    /// Neither `Send` nor `Sync`: it reaches the region of the run in
    /// work on its thread.
    thread: PhantomData<*const ()>,
}

impl std::fmt::Debug for Region<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("Region")
    }
}

impl !HoldsNoValues for Region<'_> {}

impl<'run> Region<'run> {
    pub(super) fn new() -> Self {
        Region {
            run: PhantomData,
            thread: PhantomData,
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
        let region = unsafe { &mut *region_of(thread()) };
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

    /// The items of `first`, then those of `second`, frozen.
    pub fn joined<T: Copy + Shareable>(self, first: &[T], second: &[T]) -> &'run [T] {
        self.freeze(&[first, second].concat())
    }

    /// `steps` of the run's fuel spent on work that is no waiting call
    /// (a product of large numbers): past the fuel, the run is spent, and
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
        let stacks = unsafe { &mut *super::stacks_of(thread()).as_ptr() };
        match stacks.fuel.checked_sub(steps) {
            Some(left) => {
                stacks.fuel = left;
                Ok(())
            }
            None => {
                stacks.fuel = 0;
                stacks.spent = true;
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
        super::Run::new(thread()).state(change)
    }

    /// Room for `count` values of `T`, aligned, in the region of the run
    /// in work on this thread.
    #[inline]
    fn room<T>(self, count: usize) -> NonNull<T> {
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
        let region = unsafe { &mut *region_of(thread()) };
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

    /// The items of `items` but the one at `at`, frozen
    /// (`Region::without`).
    fn without<T: Copy + Shareable>(self, items: &[T], at: usize) -> &'run [T] {
        self.region().without(items, at)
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

/// A run's region as the thread keeps it: its chunks, the last of them
/// filled up to `top`.
pub(crate) struct Regions {
    /// The chunks of the region of the run in work.
    chunks: Vec<Chunk>,
    /// Where the last chunk is filled to, and where it ends.
    top: usize,
    end: usize,
    /// Chunks of runs that ended, for the runs that follow.
    spare: Vec<Chunk>,
    /// What the regions of this thread held, for the measure.
    pub(crate) measure: RegionMeasure,
    /// The bytes the run in work froze since it was opened or taken up.
    used: usize,
    /// The bytes of chunks the regions of the runs in work hold, the
    /// nested ones too.
    held: u64,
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
        // what it holds needs no drop.
        unsafe { dealloc(self.start.as_ptr(), layout) }
    }
}

/// What the regions of a thread held: read and reset by the measure.
#[derive(Clone, Copy, Default, Debug)]
pub struct RegionMeasure {
    /// Parts of runs, from where they are opened or taken up to where
    /// they end or pause.
    pub parts: u64,
    /// Those that froze something.
    pub parts_with_region: u64,
    /// The bytes they froze, in all, and the most one froze.
    pub bytes: u64,
    pub most_bytes: u64,
    /// The bytes of chunks that moved into a `Kept` where a run paused,
    /// and how many of them its frames froze.
    pub kept_bytes: u64,
    pub kept_used: u64,
    /// The most bytes of chunks held at once by the regions of the runs
    /// in work on the thread and by the `Kept`s their pauses moved chunks
    /// into, since the measure was last read.
    pub most_held: u64,
}

/// The measure of this thread's regions since it was last read.
#[must_use]
pub fn region_measure() -> RegionMeasure {
    // SAFETY: no other reference to the regions is alive: no freeze runs.
    std::mem::take(unsafe { &mut (*region_of(thread())).measure })
}

impl Regions {
    pub(crate) const fn new() -> Self {
        Regions {
            chunks: Vec::new(),
            top: 0,
            end: 0,
            spare: Vec::new(),
            measure: RegionMeasure {
                parts: 0,
                parts_with_region: 0,
                bytes: 0,
                most_bytes: 0,
                kept_bytes: 0,
                kept_used: 0,
                most_held: 0,
            },
            used: 0,
            held: 0,
        }
    }

    #[inline]
    fn room(&mut self, bytes: usize, align: usize) -> NonNull<u8> {
        let at = self.top.next_multiple_of(align);
        if at + bytes > self.end {
            return self.room_in_new_chunk(bytes);
        }
        self.top = at + bytes;
        self.used += bytes;
        // SAFETY: `at` is within the last chunk, whose start is aligned to
        // `ALIGNMENT`, and `top` and `end` count from it.
        unsafe { self.chunks.last().expect("a chunk").start.add(at) }
    }

    /// Where items of `bytes` bytes at `end - bytes` end at the top of
    /// the last chunk, and it has `more` bytes past them: the top moved
    /// past those, and the start of the items from the chunk's pointer.
    /// None for any other items, and for none (`bytes` 0): items that
    /// end at the top of a chunk with something below the top are in it.
    #[inline]
    fn after_top(&mut self, start: *const u8, bytes: usize, more: usize) -> Option<NonNull<u8>> {
        let chunk = self.chunks.last()?;
        if bytes == 0 || more == 0 || self.top + more > self.end {
            return None;
        }
        let base = chunk.start.as_ptr() as usize;
        if start as usize + bytes != base + self.top || (start as usize) < base {
            return None;
        }
        let offset = start as usize - base;
        self.top += more;
        self.used += more;
        // SAFETY: `offset` is within the chunk: the items are in it.
        Some(unsafe { chunk.start.add(offset) })
    }

    #[cold]
    fn room_in_new_chunk(&mut self, bytes: usize) -> NonNull<u8> {
        let wanted = self
            .chunks
            .last()
            .map_or(FIRST_CHUNK, |chunk| chunk.bytes * 2)
            .max(bytes.next_power_of_two());
        let chunk = match self.spare.iter().position(|chunk| chunk.bytes >= wanted) {
            Some(index) => self.spare.swap_remove(index),
            None => Chunk::new(wanted),
        };
        self.held += chunk.bytes as u64;
        self.measure.most_held = self
            .measure
            .most_held
            .max(self.held + self.measure.kept_bytes);
        self.end = chunk.bytes;
        self.top = bytes;
        self.used += bytes;
        let start = chunk.start;
        self.chunks.push(chunk);
        start
    }

    /// The region of a run opened above the run in work: what it was is
    /// given back, to put back where the run ends (`close`).
    pub(crate) fn open(&mut self) -> OpenRegion {
        let under = OpenRegion {
            chunks: std::mem::take(&mut self.chunks),
            top: self.top,
            end: self.end,
            used: self.used,
        };
        self.top = 0;
        self.end = 0;
        self.used = 0;
        under
    }

    /// Ends the region of the run in work, its chunks kept for the runs
    /// that follow, and puts back the region under it.
    pub(crate) fn close(&mut self, under: OpenRegion) {
        self.count_part();
        let ended = std::mem::replace(&mut self.chunks, under.chunks);
        self.held -= ended.iter().map(|chunk| chunk.bytes as u64).sum::<u64>();
        self.spare.extend(ended);
        self.top = under.top;
        self.end = under.end;
        self.used = under.used;
    }

    /// Moves the chunks of the run in work into `kept`, where it pauses:
    /// its frames read what they froze there until `kept` is dropped.
    pub(crate) fn keep_in(&mut self, kept: &Kept) {
        if self.chunks.is_empty() {
            return;
        }
        let chunks = std::mem::take(&mut self.chunks);
        let bytes = chunks.iter().map(|chunk| chunk.bytes as u64).sum::<u64>();
        self.held -= bytes;
        self.measure.kept_bytes += bytes;
        self.measure.kept_used += self.used as u64;
        let _ = Boxed::new(KeptChunks(chunks), kept);
        self.top = 0;
        self.end = 0;
    }

    fn count_part(&mut self) {
        let measure = &mut self.measure;
        measure.parts += 1;
        if self.used > 0 {
            measure.parts_with_region += 1;
            measure.bytes += self.used as u64;
            measure.most_bytes = measure.most_bytes.max(self.used as u64);
        }
    }
}

impl Drop for Regions {
    fn drop(&mut self) {
        for chunk in self.chunks.drain(..).chain(self.spare.drain(..)) {
            chunk.free();
        }
    }
}

/// The region of the run under one opened, kept aside while it runs.
pub(crate) struct OpenRegion {
    chunks: Vec<Chunk>,
    top: usize,
    end: usize,
    used: usize,
}

/// The chunks of a paused run, held by its `Kept`, freed when it is
/// dropped.
struct KeptChunks(Vec<Chunk>);

// SAFETY: the chunks are never written again once they move here: the
// run that froze into them paused, and runs taken up freeze into regions
// of their own. What they hold is `Shareable` (`freeze`).
unsafe impl Shareable for KeptChunks {}

impl Drop for KeptChunks {
    fn drop(&mut self) {
        for chunk in self.0.drain(..) {
            chunk.free();
        }
    }
}

#[inline]
pub(super) fn region_of(thread: NonNull<Thread>) -> *mut Regions {
    // SAFETY: as `stacks_of`.
    unsafe { thread.as_ref() }.regions.get()
}
