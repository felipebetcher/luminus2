//! What a rule makes for itself and keeps across its steps: arrays and
//! dictionaries of `Copy` values, never changed once made, each held by a
//! `Copy` handle. A rule's frame then holds only `Copy` values, and a
//! trial copies it as bytes (`luminus_rules/CLAUDE.md`).
//!
//! `Arrays` is one store for arrays of every type. An array is a chunk
//! and a length: the first `length` values of the chunk, which no later
//! write changes. A value added to an array that ends where its chunk is
//! filled is written in place, and the new array is the chunk one longer;
//! added to any other, the array is copied to a chunk twice its length
//! first. So a rule that adds to the array it made last pays O(1)
//! amortized, and one that adds to an array it kept from before (a trial
//! that left, a branch that joins) pays one copy, then adds in place.
//!
//! No handle says where its values are: it has no equality, no order and
//! no hash, and shows only its length. So whether a value was written in
//! place, and how many arrays others made, reaches no answer. A type that
//! holds a handle has no equality either, so it cannot be a question, an
//! answer or a key.
//!
//! `Dictionary` is a map in the same store: a hash array mapped trie
//! (Bagwell, "Ideal hash trees", 2001) whose nodes are arrays. An insert
//! copies the nodes on the path to its key and no other. Its entries are
//! read only sorted by key: the order of the trie follows the hashes,
//! which may follow the numbering of handles.
//!
//! Time: O(1) to read an array, O(1) amortized to add to the latest
//! version, O(length) to add to another. A dictionary reads and inserts in
//! O(log32 of its keys) nodes, an insert copying up to 32 slots of each;
//! its entries take O(n log n) to sort. Space: every chunk stays until the
//! store is dropped, with the checker the check of a block: a lineage of
//! arrays added to in place holds at most twice its values, and each copy
//! of an older version adds a chunk.

#![allow(unsafe_code)]

use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};
use std::any::TypeId;
use std::cell::UnsafeCell;
use std::fmt;
use std::hash::{BuildHasher, Hash};
use std::marker::PhantomData;
use std::ptr::NonNull;

use crate::{Shareable, WordBuildHasher};

/// Room for values of one type, filled from the start.
struct Chunk {
    start: NonNull<u8>,
    layout: Layout,
    of: TypeId,
    capacity: u32,
    filled: u32,
}

/// The arrays and dictionaries the rules of a run make for themselves.
pub struct Arrays {
    chunks: UnsafeCell<Vec<Chunk>>,
}

// SAFETY: a write adds a value past the end of every array that reads its
// chunk (`Array::with`), so no value an array reads ever changes; and a
// reading hands out a slice of a chunk, which no later write moves.
unsafe impl Shareable for Arrays {}

impl Arrays {
    #[must_use]
    pub fn new() -> Self {
        Arrays {
            chunks: UnsafeCell::new(Vec::new()),
        }
    }
}

impl Default for Arrays {
    fn default() -> Self {
        Arrays::new()
    }
}

impl AsRef<Arrays> for Arrays {
    fn as_ref(&self) -> &Arrays {
        self
    }
}

impl Drop for Arrays {
    fn drop(&mut self) {
        for chunk in self.chunks.get_mut().drain(..) {
            if chunk.layout.size() != 0 {
                // SAFETY: the chunk was allocated with this layout
                // (`Array::copied`), and its values need no drop
                // (`T: Copy`).
                unsafe { dealloc(chunk.start.as_ptr(), chunk.layout) }
            }
        }
    }
}

/// Values of type `T` in a store of `Arrays`, never changed.
pub struct Array<T> {
    /// The chunk, counted from one; zero for the empty array.
    chunk: u32,
    length: u32,
    of: PhantomData<fn() -> T>,
}

impl<T> Clone for Array<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Array<T> {}

impl<T> fmt::Debug for Array<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "Array({})", self.length)
    }
}

impl<T> Default for Array<T> {
    fn default() -> Self {
        Array {
            chunk: 0,
            length: 0,
            of: PhantomData,
        }
    }
}

impl<T: Copy + 'static> Array<T> {
    #[must_use]
    pub fn new() -> Self {
        Array::default()
    }

    /// The array of `values`, in order.
    pub fn of(values: impl IntoIterator<Item = T>, arrays: &(impl AsRef<Arrays> + ?Sized)) -> Self {
        Array::new().extended(values, arrays)
    }

    #[must_use]
    pub fn len(self) -> usize {
        self.length as usize
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.length == 0
    }

    /// The values, in order.
    ///
    /// # Panics
    ///
    /// Where the array was made by another store.
    pub fn read(self, arrays: &(impl AsRef<Arrays> + ?Sized)) -> &[T] {
        if self.chunk == 0 {
            return &[];
        }
        let arrays = arrays.as_ref();
        // SAFETY: an `Arrays` is not `Sync`, and the reference to the
        // list of chunks ends here: what is handed out is a slice of the
        // chunk's own allocation, whose first `filled` values no write
        // changes or moves.
        let chunks = unsafe { &*arrays.chunks.get() };
        let chunk = Array::<T>::chunk_of(chunks, self.chunk);
        assert!(
            self.length <= chunk.filled,
            "an array is read from the store that made it"
        );
        let start = chunk.start.cast::<T>();
        // SAFETY: the chunk holds values of `T` (`chunk_of`), the first
        // `filled` of them written, and `length` is no more than that.
        unsafe { std::slice::from_raw_parts(start.as_ptr(), self.len()) }
    }

    /// The array with `value` after its values.
    ///
    /// # Panics
    ///
    /// Where the array was made by another store, or would hold 2^32
    /// values or more.
    #[must_use]
    pub fn with(self, value: T, arrays: &(impl AsRef<Arrays> + ?Sized)) -> Self {
        let arrays = arrays.as_ref();
        // SAFETY: an `Arrays` is not `Sync`, and this reference to the
        // list of chunks ends with this call and runs no code of a caller.
        // A slice `read` handed out points into a chunk's allocation, not
        // into this list, and covers no more than the chunk's `filled`
        // values, where nothing is written.
        let chunks = unsafe { &mut *arrays.chunks.get() };
        let length = self
            .length
            .checked_add(1)
            .expect("an array of fewer than 2^32 values");
        if self.chunk != 0 {
            let chunk = Array::<T>::chunk_of_mut(chunks, self.chunk);
            if chunk.filled == self.length && self.length < chunk.capacity {
                // SAFETY: the chunk holds values of `T`, and has room at
                // `filled`, which no array reads yet.
                unsafe {
                    chunk
                        .start
                        .cast::<T>()
                        .as_ptr()
                        .add(self.len())
                        .write(value);
                }
                chunk.filled = length;
                return Array { length, ..self };
            }
        }
        let capacity = length
            .max(4)
            .checked_next_power_of_two()
            .unwrap_or(u32::MAX);
        let chunk = Array::<T>::copied(chunks, self, capacity);
        let made = &mut chunks[chunk as usize - 1];
        // SAFETY: the chunk was just made for `capacity` values of `T`,
        // more than `self.length`, the values it was given.
        unsafe { made.start.cast::<T>().as_ptr().add(self.len()).write(value) };
        made.filled = length;
        Array {
            chunk,
            length,
            of: PhantomData,
        }
    }

    /// The array with `values` after its values.
    #[must_use]
    pub fn extended(
        self,
        values: impl IntoIterator<Item = T>,
        arrays: &(impl AsRef<Arrays> + ?Sized),
    ) -> Self {
        // One value at a time: the iterator may read this store.
        values
            .into_iter()
            .fold(self, |array, value| array.with(value, arrays))
    }

    /// The first `length` values.
    ///
    /// # Panics
    ///
    /// Where the array has fewer.
    #[must_use]
    pub fn prefix(self, length: usize) -> Self {
        assert!(length <= self.len(), "a prefix of an array is no longer");
        Array {
            length: length as u32,
            ..self
        }
    }

    /// The chunk counted `chunk` from one, which must hold values of `T`.
    fn chunk_of(chunks: &[Chunk], chunk: u32) -> &Chunk {
        let found = &chunks[chunk as usize - 1];
        assert!(
            found.of == TypeId::of::<T>(),
            "an array is read from the store that made it"
        );
        found
    }

    fn chunk_of_mut(chunks: &mut [Chunk], chunk: u32) -> &mut Chunk {
        let found = &mut chunks[chunk as usize - 1];
        assert!(
            found.of == TypeId::of::<T>(),
            "an array is read from the store that made it"
        );
        found
    }

    /// A new chunk of `capacity` values of `T`, holding the values of
    /// `array` first; its number, counted from one.
    fn copied(chunks: &mut Vec<Chunk>, array: Array<T>, capacity: u32) -> u32 {
        let layout = Layout::array::<T>(capacity as usize).expect("a chunk that fits in memory");
        let start = if layout.size() == 0 {
            NonNull::<T>::dangling().cast::<u8>()
        } else {
            // SAFETY: the layout's size is not zero.
            NonNull::new(unsafe { alloc(layout) }).unwrap_or_else(|| handle_alloc_error(layout))
        };
        if array.chunk != 0 {
            let from = Array::<T>::chunk_of(chunks, array.chunk);
            assert!(
                array.length <= from.filled,
                "an array is read from the store that made it"
            );
            // SAFETY: the first `length` values of the old chunk are
            // written values of `T`, and the new chunk has room for more
            // than them; two allocations do not overlap.
            unsafe {
                std::ptr::copy_nonoverlapping(
                    from.start.cast::<T>().as_ptr(),
                    start.cast::<T>().as_ptr(),
                    array.len(),
                );
            }
        }
        chunks.push(Chunk {
            start,
            layout,
            of: TypeId::of::<T>(),
            capacity,
            filled: array.length,
        });
        u32::try_from(chunks.len()).expect("fewer than 2^32 chunks")
    }
}

/// A map from `K` to `V` in a store of `Arrays`, never changed: an
/// insert gives another dictionary.
pub struct Dictionary<K, V> {
    root: Node<K, V>,
    length: u32,
}

struct Node<K, V> {
    /// Which of the 32 slots of five bits of the hash are taken; a node
    /// past the 64 bits holds keys of one hash, in no order of slots.
    bitmap: u32,
    children: Array<Slot<K, V>>,
}

enum Slot<K, V> {
    Entry { hash: u64, key: K, value: V },
    Node(Node<K, V>),
}

impl<K, V> Clone for Dictionary<K, V> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<K, V> Copy for Dictionary<K, V> {}
impl<K, V> Clone for Node<K, V> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<K, V> Copy for Node<K, V> {}
impl<K: Copy, V: Copy> Clone for Slot<K, V> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<K: Copy, V: Copy> Copy for Slot<K, V> {}

impl<K, V> Default for Dictionary<K, V> {
    fn default() -> Self {
        Dictionary {
            root: Node {
                bitmap: 0,
                children: Array::default(),
            },
            length: 0,
        }
    }
}

impl<K, V> fmt::Debug for Dictionary<K, V> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "Dictionary({})", self.length)
    }
}

const BITS: u32 = 5;

impl<K: Copy + Eq + Hash + 'static, V: Copy + 'static> Dictionary<K, V> {
    #[must_use]
    pub fn new() -> Self {
        Dictionary::default()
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
    pub fn get(self, key: &K, arrays: &(impl AsRef<Arrays> + ?Sized)) -> Option<V> {
        let hash = WordBuildHasher::default().hash_one(key);
        let mut node = self.root;
        let mut shift = 0;
        loop {
            let children = node.children.read(arrays);
            let slot = if shift >= u64::BITS {
                children
                    .iter()
                    .find(|slot| matches!(slot, Slot::Entry { key: kept, .. } if kept == key))?
            } else {
                let bit = 1u32 << ((hash >> shift) & 31);
                if node.bitmap & bit == 0 {
                    return None;
                }
                &children[(node.bitmap & (bit - 1)).count_ones() as usize]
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

    /// The dictionary with `value` for `key`, in place of any it had.
    #[must_use]
    pub fn insert(self, key: K, value: V, arrays: &(impl AsRef<Arrays> + ?Sized)) -> Self {
        let arrays = arrays.as_ref();
        let hash = WordBuildHasher::default().hash_one(key);
        let (root, added) = Self::inserted(self.root, 0, (hash, key, value), arrays);
        Dictionary {
            root,
            length: self.length + u32::from(added),
        }
    }

    /// The entries, sorted by key.
    pub fn entries(self, arrays: &(impl AsRef<Arrays> + ?Sized)) -> Vec<(K, V)>
    where
        K: Ord,
    {
        let mut entries = Vec::with_capacity(self.len());
        // Nodes are at most 14 deep: the stack is a node for each level.
        let mut nodes = vec![self.root];
        while let Some(node) = nodes.pop() {
            for slot in node.children.read(arrays) {
                match *slot {
                    Slot::Entry { key, value, .. } => entries.push((key, value)),
                    Slot::Node(below) => nodes.push(below),
                }
            }
        }
        entries.sort_unstable_by_key(|(key, _)| *key);
        entries
    }

    /// `node` at `shift` with the entry in, and whether its key is new.
    /// Recursion: one level for each five bits of the hash, at most 14.
    fn inserted(
        node: Node<K, V>,
        shift: u32,
        (hash, key, value): (u64, K, V),
        arrays: &Arrays,
    ) -> (Node<K, V>, bool) {
        let entry = Slot::Entry { hash, key, value };
        let children = node.children.read(arrays);
        if shift >= u64::BITS {
            let found = children
                .iter()
                .position(|slot| matches!(slot, Slot::Entry { key: kept, .. } if *kept == key));
            return match found {
                Some(at) => (
                    Node {
                        children: Dictionary::replaced(node.children, at, entry, arrays),
                        ..node
                    },
                    false,
                ),
                None => (
                    Node {
                        children: node.children.with(entry, arrays),
                        ..node
                    },
                    true,
                ),
            };
        }
        let bit = 1u32 << ((hash >> shift) & 31);
        let at = (node.bitmap & (bit - 1)).count_ones() as usize;
        if node.bitmap & bit == 0 {
            let children = if at == children.len() {
                node.children.with(entry, arrays)
            } else {
                Array::of(
                    children[..at]
                        .iter()
                        .copied()
                        .chain([entry])
                        .chain(children[at..].iter().copied()),
                    arrays,
                )
            };
            return (
                Node {
                    bitmap: node.bitmap | bit,
                    children,
                },
                true,
            );
        }
        let (slot, added) = match children[at] {
            Slot::Entry { key: kept, .. } if kept == key => (entry, false),
            Slot::Entry {
                hash: other_hash,
                key: other,
                value: other_value,
            } => {
                let empty = Node {
                    bitmap: 0,
                    children: Array::new(),
                };
                let (below, _) = Self::inserted(
                    empty,
                    shift + BITS,
                    (other_hash, other, other_value),
                    arrays,
                );
                let (below, _) = Self::inserted(below, shift + BITS, (hash, key, value), arrays);
                (Slot::Node(below), true)
            }
            Slot::Node(below) => {
                let (below, added) =
                    Self::inserted(below, shift + BITS, (hash, key, value), arrays);
                (Slot::Node(below), added)
            }
        };
        (
            Node {
                children: Dictionary::replaced(node.children, at, slot, arrays),
                ..node
            },
            added,
        )
    }

    fn replaced(
        children: Array<Slot<K, V>>,
        at: usize,
        slot: Slot<K, V>,
        arrays: &Arrays,
    ) -> Array<Slot<K, V>> {
        Array::of(
            children
                .read(arrays)
                .iter()
                .enumerate()
                .map(|(index, kept)| if index == at { slot } else { *kept }),
            arrays,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_array_kept_reads_what_it_held() {
        let arrays = Arrays::new();
        let first = Array::of([1u32, 2, 3], &arrays);
        let longer = first.with(4, &arrays);
        // `first` ends before the chunk is filled now: a copy.
        let other = first.with(5, &arrays);
        let longest = longer.with(6, &arrays);
        assert_eq!(first.read(&arrays), &[1, 2, 3]);
        assert_eq!(longer.read(&arrays), &[1, 2, 3, 4]);
        assert_eq!(other.read(&arrays), &[1, 2, 3, 5]);
        assert_eq!(longest.read(&arrays), &[1, 2, 3, 4, 6]);
        assert_eq!(longest.prefix(2).read(&arrays), &[1, 2]);
        let many = Array::of(0..1_000u64, &arrays);
        assert_eq!(many.read(&arrays).iter().sum::<u64>(), 499_500);
        assert_eq!(Array::<()>::of([(), ()], &arrays).len(), 2);
    }

    #[test]
    #[should_panic(expected = "an array is read from the store that made it")]
    fn an_array_of_another_type_is_not_read() {
        let arrays = Arrays::new();
        let words = Array::of([1u32], &arrays);
        let elsewhere = Arrays::new();
        let _ = Array::of([true], &elsewhere);
        let _ = words.read(&elsewhere);
    }

    #[test]
    fn a_dictionary_kept_reads_what_it_held() {
        let arrays = Arrays::new();
        let mut dictionary = Dictionary::new();
        let mut kept = Vec::new();
        for key in 0..300u32 {
            dictionary = dictionary.insert(key, key * 2, &arrays);
            if key % 100 == 0 {
                kept.push(dictionary);
            }
        }
        dictionary = dictionary.insert(7, 0, &arrays);
        assert_eq!(dictionary.len(), 300);
        assert_eq!(dictionary.get(&7, &arrays), Some(0));
        assert_eq!(dictionary.get(&299, &arrays), Some(598));
        assert_eq!(dictionary.get(&300, &arrays), None);
        assert_eq!(kept[1].len(), 101);
        assert_eq!(kept[1].get(&7, &arrays), Some(14));
        assert_eq!(kept[1].get(&101, &arrays), None);
        let entries = kept[1].entries(&arrays);
        assert_eq!(entries.len(), 101);
        assert!(entries.windows(2).all(|pair| pair[0].0 < pair[1].0));
    }

    /// A key whose hash is the same for every key.
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
    struct Same(u32);

    impl Hash for Same {
        fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
    }

    #[test]
    fn keys_of_one_hash_are_kept_apart() {
        let arrays = Arrays::new();
        let mut dictionary = Dictionary::new();
        for key in 0..20 {
            dictionary = dictionary.insert(Same(key), key, &arrays);
        }
        let before = dictionary;
        dictionary = dictionary.insert(Same(3), 30, &arrays);
        assert_eq!(dictionary.len(), 20);
        assert_eq!(dictionary.get(&Same(3), &arrays), Some(30));
        assert_eq!(before.get(&Same(3), &arrays), Some(3));
        assert_eq!(dictionary.get(&Same(20), &arrays), None);
        assert_eq!(dictionary.entries(&arrays)[19], (Same(19), 19));
    }
}
