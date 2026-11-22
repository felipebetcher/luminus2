//! Maps and lists frozen in a run's region, never changed: an insert or
//! a push gives another, which shares all but one path with the first.
//! What a frame changes across waits as it walks (the state of a
//! reading, a memo of what it met) is one of these, held in the frame as
//! a `Copy` handle: each change freezes the nodes on one path, and every
//! version stays readable until the run gives its region back.
//!
//! `FrozenMap` is the trie of `luminus_structures::Trie` (a hash array
//! mapped trie; its algorithm, as `Dictionary` runs it, is written there
//! once), with its nodes frozen in the region: the slots of a node are a
//! slice the region freezes. `FrozenList` is the same trie keyed by the
//! index, so a list reads, sets and pushes at any index in O(log32 of its
//! length).
//!
//! Neither has an order of entries: a map is read by key, a list by
//! index.
//!
//! Time: a read O(log32 n) nodes; an insert or a push copies up to 32
//! slots of each node on its path, O(32 log32 n). Space: each version
//! the nodes on its path, in the region, freed with the run or with the
//! call that made it.

use std::hash::Hash;
use std::marker::PhantomData;
use std::ptr::NonNull;

use luminus_structures::{Shareable, Slot, Trie, TrieNode, Writer};

use super::region::InRun;

/// A map from `K` to `V` frozen in the region of the run of lifetime
/// `'run`: an insert gives another map.
pub struct FrozenMap<'run, K, V>(Trie<FrozenNode<'run, K, V>>);

/// A node of a frozen map: its slots are a slice frozen in the region.
struct FrozenNode<'run, K, V> {
    bitmap: u32,
    children: &'run [Slot<K, V, FrozenNode<'run, K, V>>],
}

impl<K, V> Clone for FrozenNode<'_, K, V> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<K, V> Copy for FrozenNode<'_, K, V> {}

impl<'run, K: Copy, V: Copy> TrieNode for FrozenNode<'run, K, V> {
    type Key = K;
    type Value = V;
    type Slice = &'run [Slot<K, V, FrozenNode<'run, K, V>>];
    type Reader = ();

    #[inline]
    fn empty() -> Self {
        FrozenNode {
            bitmap: 0,
            children: &[],
        }
    }

    #[inline]
    fn with(bitmap: u32, children: Self::Slice) -> Self {
        FrozenNode { bitmap, children }
    }

    #[inline]
    fn bitmap(&self) -> u32 {
        self.bitmap
    }

    #[inline]
    fn slice(&self) -> Self::Slice {
        self.children
    }

    fn children<'a>(&self, (): &'a ()) -> &'a [Slot<K, V, Self>] {
        self.children
    }
}

impl<K, V> Clone for FrozenMap<'_, K, V> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<K, V> Copy for FrozenMap<'_, K, V> {}

impl<K, V> std::fmt::Debug for FrozenMap<'_, K, V> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "FrozenMap({})", self.0.len())
    }
}

impl<K: Copy, V: Copy> Default for FrozenMap<'_, K, V> {
    fn default() -> Self {
        FrozenMap(Trie::default())
    }
}

/// What makes the slices of a frozen map: the run's region.
struct InRegion<R>(R);

impl<R: Copy> Clone for InRegion<R> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<R: Copy> Copy for InRegion<R> {}

impl<'run, K: Copy + Shareable, V: Copy + Shareable, R: InRun<'run>> Writer<FrozenNode<'run, K, V>>
    for InRegion<R>
{
    #[inline]
    fn reader(&self) -> &() {
        &()
    }

    #[inline]
    fn make(
        self,
        slots: impl IntoIterator<Item = Slot<K, V, FrozenNode<'run, K, V>>>,
    ) -> &'run [Slot<K, V, FrozenNode<'run, K, V>>] {
        self.0.freeze_each(slots)
    }

    #[inline]
    fn appended(
        self,
        slice: &'run [Slot<K, V, FrozenNode<'run, K, V>>],
        slot: Slot<K, V, FrozenNode<'run, K, V>>,
    ) -> &'run [Slot<K, V, FrozenNode<'run, K, V>>] {
        self.0.with(slice, slot)
    }
}

impl<'run, K: Copy + Eq + Hash + Shareable, V: Copy + Shareable> FrozenMap<'run, K, V> {
    /// The map of no key.
    #[must_use]
    pub fn new() -> Self {
        FrozenMap::default()
    }

    #[must_use]
    pub fn len(self) -> usize {
        self.0.len()
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.0.is_empty()
    }

    /// The value of `key`, where it has one.
    #[inline]
    pub fn get(self, key: &K) -> Option<V> {
        self.0.get(&(), key)
    }

    /// The map with `value` for `key`, in place of any it had, frozen
    /// where `run` reads.
    #[must_use]
    #[inline]
    pub fn insert(self, run: impl InRun<'run>, key: K, value: V) -> Self {
        FrozenMap(self.0.insert(InRegion(run), key, value))
    }
}

/// A list of `T` frozen in the region of the run of lifetime `'run`: a
/// push or a set gives another list.
pub struct FrozenList<'run, T> {
    /// The items by their index, hashed as the index itself.
    items: FrozenMap<'run, u32, T>,
}

impl<T> Clone for FrozenList<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for FrozenList<'_, T> {}

impl<T: Copy> Default for FrozenList<'_, T> {
    fn default() -> Self {
        FrozenList {
            items: FrozenMap::default(),
        }
    }
}

impl<T> std::fmt::Debug for FrozenList<'_, T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "FrozenList({})", self.items.0.len())
    }
}

impl<'run, T: Copy + Shareable> FrozenList<'run, T> {
    /// The list of no item.
    #[must_use]
    pub fn new() -> Self {
        FrozenList::default()
    }

    #[must_use]
    pub fn len(self) -> usize {
        self.items.len()
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.items.is_empty()
    }

    /// The item at `index`, where the list is longer.
    #[inline]
    pub fn get(self, index: usize) -> Option<T> {
        let index = u32::try_from(index).ok()?;
        self.items.0.get_hashed(&(), u64::from(index), &index)
    }

    /// The list then `item`, frozen where `run` reads.
    #[must_use]
    pub fn push(self, run: impl InRun<'run>, item: T) -> Self {
        let index = self.items.len() as u32;
        FrozenList {
            items: FrozenMap(self.items.0.insert_hashed(
                InRegion(run),
                u64::from(index),
                index,
                item,
            )),
        }
    }

    /// The list with `item` at `index`, frozen where `run` reads.
    ///
    /// # Panics
    ///
    /// Where `index` is not an index of the list.
    #[must_use]
    pub fn set(self, run: impl InRun<'run>, index: usize, item: T) -> Self {
        assert!(index < self.len(), "an item set is in the list");
        let index = index as u32;
        FrozenList {
            items: FrozenMap(self.items.0.insert_hashed(
                InRegion(run),
                u64::from(index),
                index,
                item,
            )),
        }
    }

    /// The items, in order.
    pub fn iter(self) -> impl Iterator<Item = T> + 'run {
        (0..self.len()).map(move |index| self.get(index).expect("an index of the list"))
    }
}

/// A list of `T` frozen in the region of the run of lifetime `'run`,
/// grown by pushes, read as a slice: a push gives another array. Its
/// items are in room of their own, with room past them; the room counts
/// the items written in it. A push to an array as long as the items
/// written in its room writes in place, O(1); a push to any other (an
/// older version, or an array whose room is full) copies it to room
/// twice as large, O(its length). So a frame that grows several lists in
/// turn across its waits pays O(1) amortized for each push, as `Kept`'s
/// `Array` does for a rule.
///
/// No item an array reads is written again: a push writes past every
/// item written in its room, which no array reads.
pub struct FrozenArray<'run, T> {
    items: NonNull<T>,
    length: usize,
    /// The count of the room; none for the array of no item.
    room: Option<NonNull<Room>>,
    run: PhantomData<&'run [T]>,
}

/// How many items are written in the room of an array, and how many it
/// holds.
#[derive(Clone, Copy)]
struct Room {
    written: usize,
    capacity: usize,
}

impl<T> Clone for FrozenArray<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for FrozenArray<'_, T> {}

// SAFETY: the items an array reads are never written again (a push
// writes past `written`, which no array reads), and the count of its room
// is read and written only by a push, on the thread of the run, which
// runs no frame. Two copies of a paused run that push to one array each
// find the count as the other left it: the one that comes second copies.
unsafe impl<T: Shareable> Shareable for FrozenArray<'_, T> {}

impl<T> Default for FrozenArray<'_, T> {
    fn default() -> Self {
        FrozenArray {
            items: NonNull::dangling(),
            length: 0,
            room: None,
            run: PhantomData,
        }
    }
}

impl<T> std::fmt::Debug for FrozenArray<'_, T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "FrozenArray({})", self.length)
    }
}

impl<'run, T: Copy + Shareable> FrozenArray<'run, T> {
    /// The array of no item.
    #[must_use]
    pub fn new() -> Self {
        FrozenArray::default()
    }

    /// The array of `items`, frozen where `run` reads, with room for as
    /// many more.
    #[must_use]
    pub fn of(run: impl InRun<'run>, items: &[T]) -> Self {
        let region = run.region();
        let capacity = (items.len() * 2).max(4);
        let room = region.room::<T>(capacity);
        let count = region.room::<Room>(1);
        // SAFETY: `room` gave room for `capacity` items and for a count,
        // which no other reference reaches.
        unsafe {
            std::ptr::copy_nonoverlapping(items.as_ptr(), room.as_ptr(), items.len());
            count.write(Room {
                written: items.len(),
                capacity,
            });
        }
        FrozenArray {
            items: room,
            length: items.len(),
            room: Some(count),
            run: PhantomData,
        }
    }

    /// The items, frozen for the rest of the run.
    #[must_use]
    pub fn read(self) -> &'run [T] {
        // SAFETY: the first `length` items of the room are written, and
        // never written again; the room lives as long as the run's region.
        unsafe { std::slice::from_raw_parts(self.items.as_ptr(), self.length) }
    }

    /// The array then `item`, frozen where `run` reads.
    #[must_use]
    pub fn push(self, run: impl InRun<'run>, item: T) -> Self {
        if let Some(room) = self.room {
            // SAFETY: the count of the room is reached only here, on the
            // thread of the run, by no other reference.
            let count = unsafe { &mut *room.as_ptr() };
            if count.written == self.length && self.length < count.capacity {
                // SAFETY: the slot at `length` is in the room, past every
                // item written, which no array reads.
                unsafe { self.items.add(self.length).write(item) };
                count.written += 1;
                return FrozenArray {
                    length: self.length + 1,
                    ..self
                };
            }
        }
        Self::of(run, self.read()).push(run, item)
    }
}

impl<T> std::ops::Deref for FrozenArray<'_, T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        // SAFETY: as `read`.
        unsafe { std::slice::from_raw_parts(self.items.as_ptr(), self.length) }
    }
}
