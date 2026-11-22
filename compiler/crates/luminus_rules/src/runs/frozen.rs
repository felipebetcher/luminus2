//! Maps and lists frozen in a run's region, never changed: an insert or
//! a push gives another, which shares all but one path with the first.
//! What a frame changes across waits as it walks (the state of a
//! reading, a memo of what it met) is one of these, held in the frame as
//! a `Copy` handle: each change freezes the nodes on one path, and every
//! version stays readable until the run gives its region back.
//!
//! `FrozenMap` is a hash array mapped trie (Bagwell, "Ideal hash trees",
//! 2001), as `luminus_structures::Dictionary` is, with its nodes frozen in
//! the region: a node is a bitmap of which of 32 slots of five bits of
//! the hash are taken, and the slots taken, each an entry or a node.
//! Past the 64 bits of the hash a node holds keys of one hash, in no
//! order of slots. `FrozenList` is the same trie keyed by the index, so a
//! list reads, sets and pushes at any index in O(log32 of its length).
//!
//! Neither has an order of entries: a map is read by key, a list by
//! index.
//!
//! Time: a read O(log32 n) nodes; an insert or a push copies up to 32
//! slots of each node on its path, O(32 log32 n). Space: each version
//! the nodes on its path, in the region, freed with the run or with the
//! call that made it.

use std::hash::{BuildHasher, Hash};
use std::marker::PhantomData;
use std::ptr::NonNull;

use luminus_structures::{Shareable, WordBuildHasher};

use super::region::InRun;

/// The bits of the hash a node reads.
const BITS: u32 = 5;

/// A map from `K` to `V` frozen in the region of the run of lifetime
/// `'run`: an insert gives another map.
pub struct FrozenMap<'run, K, V> {
    root: Node<'run, K, V>,
    length: u32,
}

struct Node<'run, K, V> {
    /// Which of the 32 slots are taken; a node past the 64 bits of the
    /// hash holds keys of one hash, with no bitmap.
    bitmap: u32,
    children: &'run [Slot<'run, K, V>],
}

enum Slot<'run, K, V> {
    Entry { hash: u64, key: K, value: V },
    Node(Node<'run, K, V>),
}

impl<K, V> Clone for FrozenMap<'_, K, V> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<K, V> Copy for FrozenMap<'_, K, V> {}
impl<K, V> Clone for Node<'_, K, V> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<K, V> Copy for Node<'_, K, V> {}
impl<K: Copy, V: Copy> Clone for Slot<'_, K, V> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<K: Copy, V: Copy> Copy for Slot<'_, K, V> {}

impl<K, V> std::fmt::Debug for FrozenMap<'_, K, V> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "FrozenMap({})", self.length)
    }
}

impl<K, V> Default for FrozenMap<'_, K, V> {
    fn default() -> Self {
        FrozenMap {
            root: Node {
                bitmap: 0,
                children: &[],
            },
            length: 0,
        }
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
        self.length as usize
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.length == 0
    }

    /// The value of `key`, where it has one.
    pub fn get(self, key: &K) -> Option<V> {
        self.get_hashed(hash_of(key), key)
    }

    /// The map with `value` for `key`, in place of any it had, frozen
    /// where `run` reads.
    #[must_use]
    pub fn insert(self, run: impl InRun<'run>, key: K, value: V) -> Self {
        self.insert_hashed(run, hash_of(&key), key, value)
    }

    fn get_hashed(self, hash: u64, key: &K) -> Option<V> {
        let mut node = self.root;
        let mut shift = 0;
        loop {
            let slot = if shift >= u64::BITS {
                node.children
                    .iter()
                    .find(|slot| matches!(slot, Slot::Entry { key: kept, .. } if kept == key))?
            } else {
                let bit = 1u32 << ((hash >> shift) & 31);
                if node.bitmap & bit == 0 {
                    return None;
                }
                &node.children[(node.bitmap & (bit - 1)).count_ones() as usize]
            };
            match *slot {
                Slot::Entry {
                    key: kept, value, ..
                } => return (kept == *key).then_some(value),
                Slot::Node(below) => {
                    node = below;
                    shift += BITS;
                }
            }
        }
    }

    fn insert_hashed(self, run: impl InRun<'run>, hash: u64, key: K, value: V) -> Self {
        let (root, added) = Self::inserted(run, self.root, 0, (hash, key, value));
        FrozenMap {
            root,
            length: self.length + u32::from(added),
        }
    }

    /// `node` at `shift` with the entry in, and whether its key is new.
    /// Recursion: one level for each five bits of the hash, at most 14.
    fn inserted(
        run: impl InRun<'run>,
        node: Node<'run, K, V>,
        shift: u32,
        (hash, key, value): (u64, K, V),
    ) -> (Node<'run, K, V>, bool) {
        let entry = Slot::Entry { hash, key, value };
        let children = node.children;
        if shift >= u64::BITS {
            let found = children
                .iter()
                .position(|slot| matches!(slot, Slot::Entry { key: kept, .. } if *kept == key));
            return match found {
                Some(at) => (
                    Node {
                        children: replaced(run, children, at, entry),
                        ..node
                    },
                    false,
                ),
                None => (
                    Node {
                        children: run.with(children, entry),
                        ..node
                    },
                    true,
                ),
            };
        }
        let bit = 1u32 << ((hash >> shift) & 31);
        let at = (node.bitmap & (bit - 1)).count_ones() as usize;
        if node.bitmap & bit == 0 {
            let slots = (children[..at].iter().copied())
                .chain(std::iter::once(entry))
                .chain(children[at..].iter().copied());
            return (
                Node {
                    bitmap: node.bitmap | bit,
                    children: run.freeze_each(slots),
                },
                true,
            );
        }
        let (below, added) = match children[at] {
            Slot::Entry { key: kept, .. } if kept == key => {
                return (
                    Node {
                        children: replaced(run, children, at, entry),
                        ..node
                    },
                    false,
                );
            }
            Slot::Entry {
                hash: other_hash,
                key: other_key,
                value: other_value,
            } => {
                let alone = Node {
                    bitmap: 0,
                    children: &[],
                };
                let (one, _) = Self::inserted(
                    run,
                    alone,
                    shift + BITS,
                    (other_hash, other_key, other_value),
                );
                Self::inserted(run, one, shift + BITS, (hash, key, value))
            }
            Slot::Node(below) => Self::inserted(run, below, shift + BITS, (hash, key, value)),
        };
        (
            Node {
                children: replaced(run, children, at, Slot::Node(below)),
                ..node
            },
            added,
        )
    }
}

/// `slots` with `slot` at `at`, frozen.
fn replaced<'run, T: Copy + Shareable>(
    run: impl InRun<'run>,
    slots: &[T],
    at: usize,
    slot: T,
) -> &'run [T] {
    run.freeze_each(
        slots
            .iter()
            .enumerate()
            .map(|(index, &kept)| if index == at { slot } else { kept }),
    )
}

fn hash_of<K: Hash>(key: &K) -> u64 {
    WordBuildHasher::default().hash_one(key)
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

impl<T> Default for FrozenList<'_, T> {
    fn default() -> Self {
        FrozenList {
            items: FrozenMap::default(),
        }
    }
}

impl<T> std::fmt::Debug for FrozenList<'_, T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "FrozenList({})", self.items.length)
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
    pub fn get(self, index: usize) -> Option<T> {
        let index = u32::try_from(index).ok()?;
        self.items.get_hashed(u64::from(index), &index)
    }

    /// The list then `item`, frozen where `run` reads.
    #[must_use]
    pub fn push(self, run: impl InRun<'run>, item: T) -> Self {
        let index = self.items.length;
        FrozenList {
            items: self.items.insert_hashed(run, u64::from(index), index, item),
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
            items: self.items.insert_hashed(run, u64::from(index), index, item),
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
