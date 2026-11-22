//! The lists a run's frames keep across an `.await`: `Values`, on the
//! value stack of the thread.
//!
//! A list is an entry on a stack of entries, and its items are in a
//! chunk of the data stack. A `Values` is the index of its entry, counted
//! from the floor of the run, so it is `Copy`, holds no address, and moves
//! with the run when the run is saved and taken up.
//!
//! What the types force, through the lifetime `'frame` of the call that
//! made the list (`Run<'run, 'frame>`):
//!
//! - The plain function of a call is a function for every `'frame`, and
//!   its return type is written outside that binder: no return type can name
//!   `'frame`, so a call cannot return a list it made.
//! - A list of `'frame` cannot be stored where a longer lifetime is
//!   wanted: in a list its caller gave it, behind a borrow its caller
//!   lent it, or in what rules share.
//! - A frame keeps what outlives `'frame`: its own lists, and the lists its
//!   caller gave it, whose lifetime the macro names and bounds by `'run`.
//! - A list cannot be handed to a nested run (`drive`): a nested run counts
//!   its entries from its own floor, and `HoldsNoValues` refuses a call
//!   that holds a list.
//!
//! The data stack is made of chunks that never move, each twice the one
//! before. A list's items are contiguous in one chunk, so `read` lends a
//! slice of them. The slice borrows `run`, so it lives between
//! two `.await`s and is never returned. No operation writes over items a
//! slice may see: a push writes past the end of the list, or copies the
//! list to the top; a list is freed only when its call ends, and then no
//! slice of it is alive.
//!
//! A call frees the lists it made when it ends: in place
//! (`Waitable::start`), or as a frame (`resume_frame`). An entry records
//! the top of the data stack before it, so freeing to an entry puts the
//! top back there. A push that copies a list to the top, because items
//! were allocated after it, leaves an entry `Moved` there. When a call
//! ends, each list made before it that a `Moved` above its mark names is
//! copied down to the new top, so a callee may grow a list its caller
//! made.
//!
//! A value a run owns (`Owned`, `owned.rs`) is an entry too, so a call
//! frees its lists and drops its values to one mark, and a call that
//! made neither frees nothing.
//!
//! A saved run is its entries and its items, repacked in the order of the
//! entries, with its owned values moved out. Taken up, each list is allocated again in that order, so a
//! `Moved` entry finds its list below it and copies nothing.
//!
//! The safety of the module stands on these facts, with those of
//! `runs.rs`:
//!
//! - A chunk is allocated once and freed with the thread's stacks; every
//!   pointer into it is made from its start, a raw pointer, so no write to
//!   one place invalidates a slice of another.
//! - An entry's place, size and length say where written items of its
//!   type are: `make`, `push`, `room_for_one`, `free` and `restore` write
//!   them together, and only through the list's own `Values<'_, T>`, whose
//!   `T` is the type the list was made with.
//! - A handle names a live entry: by the types, a list is used only
//!   while the call that made it, or a call it was given to, runs, in the
//!   run that made it (`HoldsNoValues`); its entry is freed only when that
//!   call ends.
//! - An owned value's entry says where a value of its kind is written:
//!   `make_owned` writes them together, through `Owned<'_, T>`, whose
//!   `T` is the type it was made with; the value is dropped or moved out
//!   once, as its entry goes (`free_from`, `save`), and a value lent is
//!   marked, so no second `&mut` reaches it.
//! - No write reaches items a slice of `read` may see: a slice lives
//!   between two `.await`s of the call that took it, while no list it
//!   sees is freed, and pushes write past the end or to new room.
//!
//! Time: O(1) for each operation, but a push that copies the list, and a
//! call that ends after growing its caller's list, which copy it: O(1)
//! amortized per item, as a `Vec`. Freeing to a mark is O(the entries
//! above it). Space: the items of the lists of the calls in progress, and
//! the chunks reached, kept for the runs that follow on the thread.

use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};
use std::marker::PhantomData;
use std::mem::{MaybeUninit, align_of, size_of};
use std::ptr::NonNull;

use luminus_structures::{Array, Boxed, Kept, Shareable};

use super::owned::{Frozen, Kind};
use super::{Run, Thread};

/// The blocks of the first chunk; each chunk after holds twice as many.
/// Where items are placed, never what they are.
const FIRST_CHUNK: u32 = 256;

/// A list of `T`, made by the call of lifetime `'frame`, on the value
/// stack of its run. The one list a frame keeps across an `.await`: a
/// `Vec` is an owner, which a frame cannot hold.
///
/// It is invariant in `T`: a list is shared by every copy of its handle,
/// so a handle that let `T` shorten would let a callee push its own list
/// into a list of its caller's lists.
pub struct Values<'frame, T> {
    index: u32,
    frame: PhantomData<&'frame ()>,
    /// Invariant in `T`.
    invariant: PhantomData<fn(T) -> T>,
    /// Outlived by what `T` outlives.
    items: PhantomData<T>,
}

impl<T> Clone for Values<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Values<'_, T> {}

impl<T> std::fmt::Debug for Values<'_, T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "Values({})", self.index)
    }
}

/// What holds no `Values` and no `Region`: what a nested run is begun
/// with (`drive`), whose lists count from another floor and which
/// freezes in a region of its own.
#[diagnostic::on_unimplemented(
    message = "a list or a region cannot be handed to a nested run: `{Self}` holds a `Values` or a `Region`",
    note = "a nested run counts its lists from its own floor and freezes in its own region; copy the items into the call"
)]
pub auto trait HoldsNoValues {}

impl<T> !HoldsNoValues for Values<'_, T> {}

/// What a `Kept` boxes is a `dyn Any`, which is `'static`, and no list is:
/// so a `Kept` holds none, though its boxes hide their types.
impl HoldsNoValues for Kept {}

impl<'frame, T: Copy> Values<'frame, T> {
    /// An empty list of the call `run` runs.
    pub fn new(run: Run<'_, 'frame>) -> Self {
        Self::with_capacity(run, 0)
    }

    /// A list of the call `run` runs, holding a copy of `items`.
    pub fn of(run: Run<'_, 'frame>, items: &[T]) -> Self {
        let list = Self::with_capacity(run, items.len());
        // SAFETY: no other borrow of the stacks is alive (`stacks`).
        let values = unsafe { &mut (*run.stacks().as_ptr()).values };
        let entry = values.list(list.index);
        // SAFETY: the list has room for `items`, in memory no slice sees.
        unsafe {
            std::ptr::copy_nonoverlapping(
                items.as_ptr(),
                values.pointer(entry.at).cast::<T>(),
                items.len(),
            );
        }
        values.set_length(list.index, items.len());
        list
    }

    fn with_capacity(run: Run<'_, 'frame>, capacity: usize) -> Self {
        const {
            assert!(
                align_of::<T>() <= align_of::<Block>(),
                "an item is aligned to 16 bytes at most"
            );
        };
        // SAFETY: no other borrow of the stacks is alive (`stacks`).
        let values = unsafe { &mut (*run.stacks().as_ptr()).values };
        let index = values.make(size_of::<T>(), capacity);
        Values {
            index,
            frame: PhantomData,
            invariant: PhantomData,
            items: PhantomData,
        }
    }

    /// `item` after the last item.
    pub fn push(self, run: Run<'_, '_>, item: T) {
        // SAFETY: no other borrow of the stacks is alive (`stacks`).
        let values = unsafe { &mut (*run.stacks().as_ptr()).values };
        let length = values.list(self.index).length as usize;
        let entry = values.room_for_one(self.index);
        // SAFETY: the list has room for one item more, past the items a
        // slice may see.
        unsafe { values.pointer(entry.at).cast::<T>().add(length).write(item) };
        values.set_length(self.index, length + 1);
    }

    #[must_use]
    pub fn len(self, run: Run<'_, '_>) -> usize {
        // SAFETY: no other borrow of the stacks is alive (`stacks`).
        let values = unsafe { &(*run.stacks().as_ptr()).values };
        values.list(self.index).length as usize
    }

    #[must_use]
    pub fn is_empty(self, run: Run<'_, '_>) -> bool {
        self.len(run) == 0
    }

    /// Item `index`.
    ///
    /// # Panics
    ///
    /// Where there is no item `index`.
    #[must_use]
    pub fn get(self, run: Run<'_, '_>, index: usize) -> T {
        // SAFETY: no other borrow of the stacks is alive (`stacks`).
        let values = unsafe { &(*run.stacks().as_ptr()).values };
        let entry = values.list(self.index);
        assert!(index < entry.length as usize, "an item of the list");
        // SAFETY: the first `length` items of the list are written.
        unsafe { values.pointer(entry.at).cast::<T>().add(index).read() }
    }

    /// The items, lent until the next `.await`: the slice borrows `run`,
    /// which no frame keeps a borrow of across a yield.
    #[must_use]
    pub fn read<'a>(self, run: &'a Run<'_, '_>) -> &'a [T] {
        // SAFETY: no other borrow of the stacks is alive (`stacks`).
        let values = unsafe { &(*run.stacks().as_ptr()).values };
        let entry = values.list(self.index);
        // SAFETY: the first `length` items are written, in a chunk that
        // never moves, and nothing writes over them while the call that
        // made the list runs (the module).
        unsafe {
            std::slice::from_raw_parts(values.pointer(entry.at).cast::<T>(), entry.length as usize)
        }
    }
}

/// The items of a list, in order, by a `Copy` iterator: what a loop over
/// a list whose body waits goes over.
///
/// It holds the address of the stacks of the run's thread, as `Run` does.
pub struct Items<'frame, T> {
    list: Values<'frame, T>,
    thread: NonNull<Thread>,
    next: usize,
}

// SAFETY: as `Run`'s: the address reaches the stacks of the run in
// work, which no copy of a paused run shares with another.
unsafe impl<T: Shareable> Shareable for Items<'_, T> {}

impl<T> Clone for Items<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Items<'_, T> {}

impl<T: Copy> Iterator for Items<'_, T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        let run = Run::new(self.thread);
        (self.next < self.list.len(run)).then(|| {
            self.next += 1;
            self.list.get(run, self.next - 1)
        })
    }
}

impl<'frame, T: Copy> crate::indices::LoopOver for Values<'frame, T> {
    type Iterator = Items<'frame, T>;

    fn loop_over(self, run: Run<'_, '_>) -> Items<'frame, T> {
        Items {
            list: self,
            thread: run.thread,
            next: 0,
        }
    }
}

/// Sixteen bytes: the unit chunks are counted in, aligned for any item.
#[derive(Clone, Copy)]
#[repr(C, align(16))]
pub(super) struct Block([MaybeUninit<u8>; 16]);

/// Where items are: a chunk, and a block in it. Places are allocated in
/// increasing order.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Place {
    chunk: u32,
    block: u32,
}

/// An entry of the value stack.
#[derive(Clone, Copy, Debug)]
enum Entry {
    List(List),
    /// The list of this index, counted from the floor, was copied to the
    /// top after `before`.
    Moved {
        list: u32,
        before: Place,
    },
    /// A value the run owns, of the type `kind` says, at `at`; the data
    /// stack's top was `before` when it was made.
    Owned(OwnedValue),
}

#[derive(Clone, Copy, Debug)]
struct OwnedValue {
    at: Place,
    kind: &'static Kind,
    /// Whether it is lent to a closure (`Owned::with`).
    lent: bool,
    before: Place,
}

#[derive(Clone, Copy, Debug)]
struct List {
    at: Place,
    /// The bytes of an item.
    size: u32,
    length: u32,
    capacity: u32,
    /// The top of the data stack before the list was made.
    before: Place,
}

impl Entry {
    fn before(self) -> Place {
        match self {
            Entry::List(list) => list.before,
            Entry::Moved { before, .. } => before,
            Entry::Owned(owned) => owned.before,
        }
    }
}

/// An entry as a run saves it: its items are in the saved blocks, in the
/// order of the entries.
#[derive(Clone, Copy, Debug)]
pub(super) enum Saved {
    List {
        size: u32,
        length: u32,
        capacity: u32,
    },
    Moved {
        list: u32,
    },
    /// The next value of the saved run's owned values.
    Owned,
}

/// The lists and the owned values of a paused run: its entries, its
/// items in the order of the entries, and its owned values frozen in
/// that order, or none.
#[derive(Clone, Copy)]
pub(super) struct SavedStack {
    entries: Array<Saved>,
    items: Array<Block>,
    owned: Option<Boxed<Frozen>>,
}

/// A chunk of the data stack: allocated once, never moved, freed when the
/// thread's stacks are.
struct Chunk {
    start: NonNull<Block>,
    blocks: u32,
}

impl Chunk {
    fn new(blocks: u32) -> Self {
        let layout = Layout::array::<Block>(blocks as usize).expect("a chunk that fits in memory");
        // SAFETY: a chunk holds at least `FIRST_CHUNK` blocks.
        let start = NonNull::new(unsafe { alloc(layout) })
            .unwrap_or_else(|| handle_alloc_error(layout))
            .cast();
        Chunk { start, blocks }
    }
}

impl Drop for Chunk {
    fn drop(&mut self) {
        let layout = Layout::array::<Block>(self.blocks as usize).expect("the layout it had");
        // SAFETY: allocated with this layout, and no slice of it outlives
        // the thread's stacks.
        unsafe { dealloc(self.start.as_ptr().cast(), layout) }
    }
}

/// The value stack of a thread.
pub(super) struct ValueStack {
    entries: Vec<Entry>,
    chunks: Vec<Chunk>,
    /// Where the next items go.
    top: Place,
    /// Where the run in work starts on the stack of entries.
    pub(super) floor: usize,
    /// Where the items of lists copied down are kept meanwhile.
    scratch: Vec<Block>,
}

impl ValueStack {
    pub(super) const fn new() -> Self {
        ValueStack {
            entries: Vec::new(),
            chunks: Vec::new(),
            top: Place { chunk: 0, block: 0 },
            floor: 0,
            scratch: Vec::new(),
        }
    }

    /// The lists of every run.
    pub(super) fn alive(&self) -> usize {
        self.entries
            .iter()
            .filter(|entry| matches!(entry, Entry::List(_)))
            .count()
    }

    /// The values every run owns.
    pub(super) fn owned_alive(&self) -> usize {
        self.entries
            .iter()
            .filter(|entry| matches!(entry, Entry::Owned(_)))
            .count()
    }

    /// `value`, owned by the run in work, on the data stack; its index
    /// from the floor. `kind` is `T`'s.
    #[inline]
    pub(super) fn make_owned<T>(&mut self, value: T, kind: &'static Kind) -> u32 {
        const {
            assert!(
                align_of::<T>() <= align_of::<Block>(),
                "an owned value is aligned to 16 bytes at most"
            );
        };
        let before = self.top;
        let at = self.allocate(blocks_of(size_of::<T>(), 1));
        // SAFETY: the room holds a `T`, aligned for it, above the top,
        // where no slice and no lent value is.
        unsafe { self.pointer(at).cast::<T>().write(value) };
        self.entries.push(Entry::Owned(OwnedValue {
            at,
            kind,
            lent: false,
            before,
        }));
        self.mark() - 1
    }

    fn owned_mut(&mut self, index: u32) -> &mut OwnedValue {
        match &mut self.entries[self.floor + index as usize] {
            Entry::Owned(owned) => owned,
            _ => unreachable!("an owned value is named by its own entry"),
        }
    }

    /// Where the owned value of `index` is, lent until `give_back`.
    ///
    /// # Panics
    ///
    /// Where it is lent already.
    #[inline]
    pub(super) fn lend(&mut self, index: u32) -> *mut u8 {
        let owned = self.owned_mut(index);
        assert!(!owned.lent, "an owned value is lent once at a time");
        owned.lent = true;
        let at = owned.at;
        self.pointer(at)
    }

    /// The owned value of `index`, lent by `lend`, given back.
    #[inline]
    pub(super) fn give_back(&mut self, index: u32) {
        self.owned_mut(index).lent = false;
    }

    /// The entries of the run in work.
    #[inline]
    pub(super) fn mark(&self) -> u32 {
        u32::try_from(self.entries.len() - self.floor).expect("fewer than 2^32 lists")
    }

    fn list(&self, index: u32) -> List {
        match self.entries[self.floor + index as usize] {
            Entry::List(list) => list,
            _ => unreachable!("a list is named by its own entry"),
        }
    }

    fn list_mut(&mut self, index: u32) -> &mut List {
        match &mut self.entries[self.floor + index as usize] {
            Entry::List(list) => list,
            _ => unreachable!("a list is named by its own entry"),
        }
    }

    fn set_length(&mut self, index: u32, length: usize) {
        self.list_mut(index).length = u32::try_from(length).expect("fewer than 2^32 items");
    }

    /// The first byte of the block at `at`.
    fn pointer(&self, at: Place) -> *mut u8 {
        let chunk = &self.chunks[at.chunk as usize];
        debug_assert!(at.block <= chunk.blocks);
        // SAFETY: in the chunk's allocation, or one past its end.
        unsafe { chunk.start.as_ptr().add(at.block as usize).cast() }
    }

    /// A new list of items of `size` bytes, with room for `capacity`; its
    /// index from the floor.
    fn make(&mut self, size: usize, capacity: usize) -> u32 {
        let before = self.top;
        let blocks = blocks_of(size, capacity);
        let at = self.allocate(blocks);
        self.entries.push(Entry::List(List {
            at,
            size: u32::try_from(size).expect("an item of fewer than 2^32 bytes"),
            length: 0,
            capacity: u32::try_from(capacity).expect("fewer than 2^32 items"),
            before,
        }));
        self.mark() - 1
    }

    /// The list of `index`, with room for one item more: grown in place
    /// where it is the last list and its items end at the top, and copied
    /// to the top otherwise.
    fn room_for_one(&mut self, index: u32) -> List {
        let list = self.list(index);
        if list.length < list.capacity {
            return list;
        }
        let capacity = (list.capacity * 2).max(4);
        let old_blocks = blocks_of(list.size as usize, list.capacity as usize);
        let new_blocks = blocks_of(list.size as usize, capacity as usize);
        let last = self.floor + index as usize + 1 == self.entries.len();
        let ends_at_top = Place {
            chunk: list.at.chunk,
            block: list.at.block + old_blocks,
        } == self.top;
        let fits = self
            .chunks
            .get(list.at.chunk as usize)
            .is_some_and(|chunk| list.at.block + new_blocks <= chunk.blocks);
        if last && ends_at_top && fits {
            self.top.block = list.at.block + new_blocks;
            self.list_mut(index).capacity = capacity;
            return self.list(index);
        }
        let before = self.top;
        let at = self.allocate(new_blocks);
        // SAFETY: the old items and the new room are in chunks that do
        // not move; the new room is above the top, where nothing is.
        unsafe {
            std::ptr::copy_nonoverlapping(
                self.pointer(list.at),
                self.pointer(at),
                list.size as usize * list.length as usize,
            );
        }
        let moved = self.list_mut(index);
        moved.at = at;
        moved.capacity = capacity;
        self.entries.push(Entry::Moved {
            list: index,
            before,
        });
        self.list(index)
    }

    /// Room for `blocks` at the top.
    fn allocate(&mut self, blocks: u32) -> Place {
        if self.chunks.is_empty() {
            self.chunks.push(Chunk::new(FIRST_CHUNK.max(blocks)));
        }
        loop {
            let chunk = &self.chunks[self.top.chunk as usize];
            if self.top.block + blocks <= chunk.blocks {
                let at = self.top;
                self.top.block += blocks;
                return at;
            }
            let next = self.top.chunk as usize + 1;
            let wanted = (chunk.blocks * 2).max(blocks);
            if next == self.chunks.len() {
                self.chunks.push(Chunk::new(wanted));
            } else if self.chunks[next].blocks < blocks {
                // Nothing is in a chunk above the top.
                self.chunks[next] = Chunk::new(wanted);
            }
            self.top = Place {
                chunk: u32::try_from(next).expect("fewer than 2^32 chunks"),
                block: 0,
            };
        }
    }

    /// The lists and the owned values made since `mark` freed, and the
    /// lists made before it that were copied above it copied down to the
    /// new top.
    #[inline]
    pub(super) fn free(&mut self, mark: u32) {
        if self.floor + (mark as usize) < self.entries.len() {
            self.free_from(mark);
        }
    }

    #[inline(never)]
    fn free_from(&mut self, mark: u32) {
        let from = self.floor + mark as usize;
        let reset = self.entries[from].before();
        for entry in self.entries[from..].iter().rev() {
            if let Entry::Owned(owned) = *entry {
                // SAFETY: the value is written there, as its kind, and is
                // dropped once: its entry goes below.
                unsafe { (owned.kind.drop)(self.pointer(owned.at)) };
            }
        }
        let mut kept: Vec<u32> = Vec::new();
        for entry in &self.entries[from..] {
            if let Entry::Moved { list, .. } = *entry
                && list < mark
                && !kept.contains(&list)
            {
                kept.push(list);
            }
        }
        self.entries.truncate(from);
        self.top = reset;
        if kept.is_empty() {
            return;
        }
        // Their items are above the new top, where the copies down may
        // write: they go through the scratch first.
        kept.retain(|list| self.list(*list).at >= reset);
        self.scratch.clear();
        for &list in &kept {
            let entry = self.list(list);
            let blocks = blocks_of(entry.size as usize, entry.length as usize) as usize;
            let start = self.scratch.len();
            self.scratch.reserve(blocks);
            // SAFETY: the scratch has room for `blocks`, and the items are
            // written in the chunk, which no write has reached since they
            // were freed.
            unsafe {
                std::ptr::copy_nonoverlapping(
                    self.pointer(entry.at).cast::<Block>(),
                    self.scratch.as_mut_ptr().add(start),
                    blocks,
                );
                self.scratch.set_len(start + blocks);
            }
        }
        let mut read = 0;
        for &list in &kept {
            let entry = self.list(list);
            let blocks = blocks_of(entry.size as usize, entry.length as usize) as usize;
            let before = self.top;
            let at = self.allocate(blocks_of(entry.size as usize, entry.capacity as usize));
            // SAFETY: the room is above the top, and the scratch holds the
            // items.
            unsafe {
                std::ptr::copy_nonoverlapping(
                    self.scratch.as_ptr().add(read),
                    self.pointer(at).cast::<Block>(),
                    blocks,
                );
            }
            read += blocks;
            self.list_mut(list).at = at;
            self.entries.push(Entry::Moved { list, before });
        }
    }

    /// The entries, the items and the owned values of the run in work,
    /// saved, and gone from the stack: the owned values move into `kept`.
    pub(super) fn save(&mut self, kept: &Kept) -> SavedStack {
        let entries = &self.entries[self.floor..];
        let saved = Array::of(
            entries.iter().map(|entry| match *entry {
                Entry::List(list) => Saved::List {
                    size: list.size,
                    length: list.length,
                    capacity: list.capacity,
                },
                Entry::Moved { list, .. } => Saved::Moved { list },
                Entry::Owned(_) => Saved::Owned,
            }),
            kept,
        );
        let owned: Vec<_> = entries
            .iter()
            .filter_map(|entry| match *entry {
                Entry::Owned(owned) => {
                    assert!(!owned.lent, "no value is lent where a run pauses");
                    // SAFETY: the value is written there, as its kind; it
                    // moves out once, as its entry goes below.
                    Some(unsafe { (owned.kind.freeze)(self.pointer(owned.at)) })
                }
                _ => None,
            })
            .collect();
        let mut blocks: Vec<Block> = Vec::new();
        for entry in entries {
            if let Entry::List(list) = *entry {
                let count = blocks_of(list.size as usize, list.length as usize) as usize;
                let start = blocks.len();
                blocks.reserve(count);
                // SAFETY: the items are written, and the vector has room.
                unsafe {
                    std::ptr::copy_nonoverlapping(
                        self.pointer(list.at).cast::<Block>(),
                        blocks.as_mut_ptr().add(start),
                        count,
                    );
                    blocks.set_len(start + count);
                }
            }
        }
        if let Some(first) = entries.first().map(|entry| entry.before()) {
            self.top = first;
        }
        self.entries.truncate(self.floor);
        SavedStack {
            entries: saved,
            items: Array::of(blocks, kept),
            owned: (!owned.is_empty()).then(|| Boxed::new(Frozen(owned), kept)),
        }
    }

    /// A saved run's lists and owned values, on top of the run in work,
    /// which was just opened: each list allocated again in the order of
    /// its entries, and each value a clone of the one saved.
    pub(super) fn restore(&mut self, kept: &Kept, saved: SavedStack) {
        let items = saved.items.read(kept);
        let mut owned = saved.owned.map(|frozen| frozen.read(kept).0.iter());
        let mut read = 0;
        for entry in saved.entries.read(kept) {
            let before = self.top;
            match *entry {
                Saved::List {
                    size,
                    length,
                    capacity,
                } => {
                    let at = self.allocate(blocks_of(size as usize, capacity as usize));
                    let count = blocks_of(size as usize, length as usize) as usize;
                    // SAFETY: the room is above the top, and the saved
                    // blocks hold the items.
                    unsafe {
                        std::ptr::copy_nonoverlapping(
                            items[read..read + count].as_ptr(),
                            self.pointer(at).cast::<Block>(),
                            count,
                        );
                    }
                    read += count;
                    self.entries.push(Entry::List(List {
                        at,
                        size,
                        length,
                        capacity,
                        before,
                    }));
                }
                Saved::Moved { list } => self.entries.push(Entry::Moved { list, before }),
                Saved::Owned => {
                    let value = owned
                        .as_mut()
                        .and_then(Iterator::next)
                        .expect("a saved run holds each value it owned");
                    value.restore(self);
                }
            }
        }
    }
}

/// The blocks that hold `count` items of `size` bytes.
fn blocks_of(size: usize, count: usize) -> u32 {
    u32::try_from((size * count).div_ceil(size_of::<Block>())).expect("fewer than 2^32 blocks")
}
