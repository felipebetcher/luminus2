//! What a rule makes for itself and keeps across its steps: arrays and
//! dictionaries of `Copy` values, and finished values of any type, never
//! changed once made, each held by a `Copy` handle. A rule's frame then
//! holds only `Copy` values, and a trial copies it as bytes
//! (`luminus_rules/CLAUDE.md`).
//!
//! `Kept` is one store for all of them. An array is a chunk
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
//! `Dictionary` is a map in the same store: the hash array mapped trie of
//! `trie.rs` (Bagwell, "Ideal hash trees", 2001) whose nodes are arrays
//! (`KeptNode`). An insert
//! copies the nodes on the path to its key and no other. Its entries are
//! read only sorted by key: the order of the trie follows the hashes,
//! which may follow the numbering of handles.
//!
//! `Boxed` is a value of any type kept whole: what a rule keeps that is
//! finished but not `Copy`, as the tree of a comparison in work. To
//! change it is to keep another.
//!
//! Time: O(1) to read an array, O(1) amortized to add to the latest
//! version, O(length) to add to another. A dictionary reads and inserts in
//! O(log32 of its keys) nodes, an insert or a removal copying up to 32
//! slots of each; its entries take O(n log n) to sort. A boxed value is
//! kept and read in O(1). Space: every chunk and box stays until the
//! store is dropped, with the checker the check of a block: a lineage of
//! arrays added to in place holds at most twice its values, and each copy
//! of an older version adds a chunk.

#![allow(unsafe_code)]

use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};
use std::any::{Any, TypeId};
use std::cell::UnsafeCell;
use std::fmt;
use std::hash::Hash;
use std::marker::PhantomData;
use std::ptr::NonNull;

use super::trie::{self, BITS, Slot, Trie, TrieNode, Writer};
use super::{Arena, Handle};
use crate::Shareable;

/// Room for values of one type, filled from the start.
struct Chunk {
    start: NonNull<u8>,
    layout: Layout,
    of: TypeId,
    capacity: u32,
    filled: u32,
}

/// The arrays, dictionaries and boxed values the rules of a run make
/// for themselves.
pub struct Kept {
    chunks: UnsafeCell<Vec<Chunk>>,
    boxes: Arena<Box<dyn Any + Shareable>>,
}

// SAFETY: a write adds a value past the end of every array that reads its
// chunk (`Array::with`), so no value an array reads ever changes; and a
// reading hands out a slice of a chunk, which no later write moves.
unsafe impl Shareable for Kept {}

impl Kept {
    #[must_use]
    pub fn new() -> Self {
        Kept {
            chunks: UnsafeCell::new(Vec::new()),
            boxes: Arena::new(),
        }
    }
}

impl Default for Kept {
    fn default() -> Self {
        Kept::new()
    }
}

impl AsRef<Kept> for Kept {
    fn as_ref(&self) -> &Kept {
        self
    }
}

impl Drop for Kept {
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

/// The room of a chunk an array of `length` values is copied to, to
/// grow in place: twice what it held, so that a lineage of arrays added
/// to copies each value O(1) times.
fn room(length: u32) -> u32 {
    length
        .max(4)
        .checked_next_power_of_two()
        .unwrap_or(u32::MAX)
}

/// Values of type `T` in a store of `Kept`, never changed.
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
    pub fn of(values: impl IntoIterator<Item = T>, kept: &(impl AsRef<Kept> + ?Sized)) -> Self {
        Array::new().extended(values, kept)
    }

    #[must_use]
    pub fn len(self) -> usize {
        self.length as usize
    }

    /// The array as one word, for the engine to hand back one it made in
    /// the world's store (`luminus_rules`, `in_order`). Its chunk is a
    /// number of the order the arrays were made in, so only the crossing
    /// reads it (`clippy.toml`).
    #[must_use]
    pub fn word(self) -> u64 {
        u64::from(self.chunk) << 32 | u64::from(self.length)
    }

    /// The array a word stands for. A word of another type's array is
    /// refused where it is read (`read`).
    #[must_use]
    pub fn from_word(word: u64) -> Self {
        Array {
            chunk: (word >> 32) as u32,
            length: word as u32,
            of: PhantomData,
        }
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
    #[inline]
    pub fn read(self, kept: &(impl AsRef<Kept> + ?Sized)) -> &[T] {
        if self.chunk == 0 {
            return &[];
        }
        let kept = kept.as_ref();
        // SAFETY: an `Kept` is not `Sync`, and the reference to the
        // list of chunks ends here: what is handed out is a slice of the
        // chunk's own allocation, whose first `filled` values no write
        // changes or moves.
        let chunks = unsafe { &*kept.chunks.get() };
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
    #[inline]
    pub fn with(self, value: T, kept: &(impl AsRef<Kept> + ?Sized)) -> Self {
        let kept = kept.as_ref();
        // SAFETY: an `Kept` is not `Sync`, and this reference to the
        // list of chunks ends with this call and runs no code of a caller.
        // A slice `read` handed out points into a chunk's allocation, not
        // into this list, and covers no more than the chunk's `filled`
        // values, where nothing is written.
        let chunks = unsafe { &mut *kept.chunks.get() };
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
        let chunk = Array::<T>::copied(chunks, self, room(length));
        let made = &mut chunks[chunk as usize - 1];
        // SAFETY: the chunk was just made for `room(length)` values of
        // `T`, more than `self.length`, the values it was given.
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
        kept: &(impl AsRef<Kept> + ?Sized),
    ) -> Self {
        // One value at a time: the iterator may read this store. Room
        // for as many as it promises is made first, so that they are
        // written in place.
        let values = values.into_iter();
        let reserved = self.reserved(values.size_hint().0, kept.as_ref());
        values.fold(reserved, |array, value| array.with(value, kept))
    }

    /// The array, in a chunk where `more` values after it can be written
    /// in place. A new chunk for an array that has values has room to
    /// grow as `with` gives it, so that extending the latest version
    /// again and again copies each value O(1) times; the first chunk of
    /// an array holds what is asked.
    fn reserved(self, more: usize, kept: &Kept) -> Self {
        if more == 0 {
            return self;
        }
        let wanted = u32::try_from(self.len() + more).expect("an array of fewer than 2^32 values");
        // SAFETY: as in `with`.
        let chunks = unsafe { &mut *kept.chunks.get() };
        if self.chunk != 0 {
            let chunk = Array::<T>::chunk_of_mut(chunks, self.chunk);
            if chunk.filled == self.length && wanted <= chunk.capacity {
                return self;
            }
        }
        let capacity = match self.chunk {
            0 => wanted.max(4),
            _ => room(wanted),
        };
        let chunk = Array::<T>::copied(chunks, self, capacity);
        Array { chunk, ..self }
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

/// A value of type `T` kept whole in a store of `Kept`, never changed.
pub struct Boxed<T> {
    id: Handle<Box<dyn Any + Shareable>>,
    of: PhantomData<fn() -> T>,
}

impl<T> Clone for Boxed<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Boxed<T> {}

impl<T> fmt::Debug for Boxed<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "Boxed")
    }
}

impl<T: Any + Shareable> Boxed<T> {
    /// `value`, kept.
    pub fn new(value: T, kept: &(impl AsRef<Kept> + ?Sized)) -> Self {
        Boxed {
            id: kept.as_ref().boxes.push(Box::new(value)),
            of: PhantomData,
        }
    }

    /// The value kept.
    ///
    /// # Panics
    ///
    /// Where it was kept by another store.
    #[inline]
    pub fn read(self, kept: &(impl AsRef<Kept> + ?Sized)) -> &T {
        let value: &dyn Any = &**kept.as_ref().boxes.get(self.id);
        value
            .downcast_ref()
            .expect("a value is read from the store that kept it")
    }
}

/// A map from `K` to `V` in a store of `Kept`, never changed: an
/// insert gives another dictionary.
pub struct Dictionary<K: Copy + 'static, V: Copy + 'static>(Trie<KeptNode<K, V>>);

/// A node of a dictionary: its slots are an array of the store.
pub struct KeptNode<K, V> {
    bitmap: u32,
    children: Array<Slot<K, V, KeptNode<K, V>>>,
}

impl<K, V> Clone for KeptNode<K, V> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<K, V> Copy for KeptNode<K, V> {}

impl<K: Copy + 'static, V: Copy + 'static> TrieNode for KeptNode<K, V> {
    type Key = K;
    type Value = V;
    type Slice = Array<Slot<K, V, KeptNode<K, V>>>;
    type Reader = Kept;

    #[inline]
    fn empty() -> Self {
        KeptNode {
            bitmap: 0,
            children: Array::default(),
        }
    }

    #[inline]
    fn with(bitmap: u32, children: Self::Slice) -> Self {
        KeptNode { bitmap, children }
    }

    #[inline]
    fn bitmap(&self) -> u32 {
        self.bitmap
    }

    #[inline]
    fn slice(&self) -> Self::Slice {
        self.children
    }

    #[inline]
    fn children<'a>(&self, kept: &'a Kept) -> &'a [Slot<K, V, Self>] {
        self.children.read(kept)
    }
}

impl<K: Copy + 'static, V: Copy + 'static> Writer<KeptNode<K, V>> for &Kept {
    #[inline]
    fn reader(&self) -> &Kept {
        self
    }

    #[inline]
    fn make(
        self,
        slots: impl IntoIterator<Item = Slot<K, V, KeptNode<K, V>>>,
    ) -> Array<Slot<K, V, KeptNode<K, V>>> {
        Array::of(slots, self)
    }

    #[inline]
    fn appended(
        self,
        slice: Array<Slot<K, V, KeptNode<K, V>>>,
        slot: Slot<K, V, KeptNode<K, V>>,
    ) -> Array<Slot<K, V, KeptNode<K, V>>> {
        slice.with(slot, self)
    }
}

impl<K: Copy + 'static, V: Copy + 'static> Clone for Dictionary<K, V> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<K: Copy + 'static, V: Copy + 'static> Copy for Dictionary<K, V> {}

impl<K: Copy + 'static, V: Copy + 'static> Default for Dictionary<K, V> {
    fn default() -> Self {
        Dictionary(Trie::default())
    }
}

impl<K: Copy + 'static, V: Copy + 'static> fmt::Debug for Dictionary<K, V> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "Dictionary({})", self.0.length)
    }
}

impl<K: Copy + Eq + Hash + 'static, V: Copy + 'static> Dictionary<K, V> {
    #[must_use]
    pub fn new() -> Self {
        Dictionary::default()
    }

    /// The dictionary of `entries`, whose keys are distinct; each node is
    /// made once.
    ///
    /// # Panics
    ///
    /// Where two keys are equal.
    pub fn of(
        entries: impl IntoIterator<Item = (K, V)>,
        kept: &(impl AsRef<Kept> + ?Sized),
    ) -> Self {
        let mut hashed: Vec<(u64, K, V)> = entries
            .into_iter()
            .map(|(key, value)| (trie::hash_of(&key), key, value))
            .collect();
        let length = u32::try_from(hashed.len()).expect("fewer than 2^32 keys");
        Dictionary(Trie {
            root: Self::built(&mut hashed, 0, kept.as_ref()),
            length,
        })
    }

    /// The node at `shift` of `entries`, whose hashes agree below it.
    /// Recursion: one level for each five bits of the hash, at most 14.
    fn built(entries: &mut [(u64, K, V)], shift: u32, kept: &Kept) -> KeptNode<K, V> {
        let entry = |&(hash, key, value): &(u64, K, V)| Slot::Entry { hash, key, value };
        if shift >= u64::BITS {
            // Equal keys have equal hashes, so they meet here.
            for (at, (_, key, _)) in entries.iter().enumerate() {
                assert!(
                    entries[..at].iter().all(|(_, other, _)| other != key),
                    "the keys of a dictionary built are distinct"
                );
            }
            return KeptNode {
                bitmap: 0,
                children: Array::of(entries.iter().map(entry), kept),
            };
        }
        let slot_of = |hash: u64| (hash >> shift) & 31;
        entries.sort_by_key(|&(hash, ..)| slot_of(hash));
        let mut bitmap = 0;
        let mut slots = Vec::new();
        let mut start = 0;
        while start < entries.len() {
            let slot = slot_of(entries[start].0);
            let end = start
                + entries[start..]
                    .iter()
                    .take_while(|&&(hash, ..)| slot_of(hash) == slot)
                    .count();
            bitmap |= 1 << slot;
            slots.push(match &mut entries[start..end] {
                [one] => entry(one),
                group => Slot::Node(Self::built(group, shift + BITS, kept)),
            });
            start = end;
        }
        KeptNode {
            bitmap,
            children: Array::of(slots, kept),
        }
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
    pub fn get(self, key: &K, kept: &(impl AsRef<Kept> + ?Sized)) -> Option<V> {
        self.0.get(kept.as_ref(), key)
    }

    /// The dictionary with `value` for `key`, in place of any it had.
    #[must_use]
    #[inline]
    pub fn insert(self, key: K, value: V, kept: &(impl AsRef<Kept> + ?Sized)) -> Self {
        Dictionary(self.0.insert(kept.as_ref(), key, value))
    }

    /// The dictionary without `key`.
    #[must_use]
    pub fn remove(self, key: &K, kept: &(impl AsRef<Kept> + ?Sized)) -> Self {
        let kept = kept.as_ref();
        let hash = trie::hash_of(key);
        match Self::removed(self.0.root, 0, hash, key, kept) {
            Some(root) => Dictionary(Trie {
                root,
                length: self.0.length - 1,
            }),
            None => self,
        }
    }

    /// `node` at `shift` without `key`; none where it has no such key.
    /// A node left empty stays, and reads as holding nothing. Recursion:
    /// one level for each five bits of the hash, at most 14.
    fn removed(
        node: KeptNode<K, V>,
        shift: u32,
        hash: u64,
        key: &K,
        kept: &Kept,
    ) -> Option<KeptNode<K, V>> {
        let children = node.children.read(kept);
        let without = |at: usize| {
            Array::of(
                children[..at].iter().chain(&children[at + 1..]).copied(),
                kept,
            )
        };
        if shift >= u64::BITS {
            let at = children
                .iter()
                .position(|slot| matches!(slot, Slot::Entry { key: kept, .. } if kept == key))?;
            return Some(KeptNode {
                children: without(at),
                ..node
            });
        }
        let bit = 1u32 << ((hash >> shift) & 31);
        if node.bitmap & bit == 0 {
            return None;
        }
        let at = (node.bitmap & (bit - 1)).count_ones() as usize;
        let below = match children[at] {
            Slot::Entry { key: kept, .. } if kept == *key => None,
            Slot::Entry { .. } => return None,
            Slot::Node(below) => Some(Self::removed(below, shift + BITS, hash, key, kept)?),
        };
        Some(match below {
            Some(below) if !below.children.is_empty() => KeptNode {
                children: trie::replaced(kept, node, at, Slot::Node(below)),
                ..node
            },
            _ => KeptNode {
                bitmap: node.bitmap & !bit,
                children: without(at),
            },
        })
    }

    /// The entries, sorted by key.
    pub fn entries(self, kept: &(impl AsRef<Kept> + ?Sized)) -> Vec<(K, V)>
    where
        K: Ord,
    {
        self.entries_by(kept, Ord::cmp)
    }

    /// The entries, sorted by `order`, which tells every two keys apart:
    /// a key that is a handle has no order of its own, and is ordered by
    /// what it is the handle of. Where assertions run, two keys `order`
    /// finds equal are a fault, since their order would follow the
    /// hashes.
    pub fn entries_by(
        self,
        kept: &(impl AsRef<Kept> + ?Sized),
        mut order: impl FnMut(&K, &K) -> std::cmp::Ordering,
    ) -> Vec<(K, V)> {
        let mut entries = Vec::with_capacity(self.len());
        // Nodes are at most 14 deep: the stack is a node for each level.
        let mut nodes = vec![self.0.root];
        while let Some(node) = nodes.pop() {
            for slot in node.children.read(kept) {
                match *slot {
                    Slot::Entry { key, value, .. } => entries.push((key, value)),
                    Slot::Node(below) => nodes.push(below),
                }
            }
        }
        entries.sort_unstable_by(|(first, _), (second, _)| order(first, second));
        debug_assert!(
            entries
                .windows(2)
                .all(|pair| order(&pair[0].0, &pair[1].0).is_ne()),
            "an order that ties two keys of a dictionary"
        );
        entries
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_array_kept_reads_what_it_held() {
        let kept = Kept::new();
        let first = Array::of([1u32, 2, 3], &kept);
        let longer = first.with(4, &kept);
        // `first` ends before the chunk is filled now: a copy.
        let other = first.with(5, &kept);
        let longest = longer.with(6, &kept);
        assert_eq!(first.read(&kept), &[1, 2, 3]);
        assert_eq!(longer.read(&kept), &[1, 2, 3, 4]);
        assert_eq!(other.read(&kept), &[1, 2, 3, 5]);
        assert_eq!(longest.read(&kept), &[1, 2, 3, 4, 6]);
        assert_eq!(longest.prefix(2).read(&kept), &[1, 2]);
        let many = Array::of(0..1_000u64, &kept);
        assert_eq!(many.read(&kept).iter().sum::<u64>(), 499_500);
        assert_eq!(Array::<()>::of([(), ()], &kept).len(), 2);
    }

    #[test]
    fn a_value_boxed_reads_as_kept() {
        let kept = Kept::new();
        let words = Boxed::new(vec![1u32, 2], &kept);
        let text = Boxed::new(String::from("kept"), &kept);
        assert_eq!(words.read(&kept), &[1, 2]);
        assert_eq!(text.read(&kept), "kept");
    }

    #[test]
    #[should_panic(expected = "an array is read from the store that made it")]
    fn an_array_of_another_type_is_not_read() {
        let kept = Kept::new();
        let words = Array::of([1u32], &kept);
        let elsewhere = Kept::new();
        let _ = Array::of([true], &elsewhere);
        let _ = words.read(&elsewhere);
    }

    #[test]
    fn a_dictionary_kept_reads_what_it_held() {
        let kept = Kept::new();
        let mut dictionary = Dictionary::new();
        let mut versions = Vec::new();
        for key in 0..300u32 {
            dictionary = dictionary.insert(key, key * 2, &kept);
            if key % 100 == 0 {
                versions.push(dictionary);
            }
        }
        dictionary = dictionary.insert(7, 0, &kept);
        assert_eq!(dictionary.len(), 300);
        let fewer = (0..300)
            .step_by(2)
            .fold(dictionary, |fewer, key| fewer.remove(&key, &kept));
        assert_eq!(fewer.len(), 150);
        assert_eq!(fewer.remove(&2, &kept).len(), 150);
        assert_eq!(fewer.get(&2, &kept), None);
        assert_eq!(fewer.get(&7, &kept), Some(0));
        assert_eq!(fewer.entries(&kept).len(), 150);
        assert_eq!(dictionary.get(&2, &kept), Some(4));
        assert_eq!(dictionary.get(&7, &kept), Some(0));
        assert_eq!(dictionary.get(&299, &kept), Some(598));
        assert_eq!(dictionary.get(&300, &kept), None);
        assert_eq!(versions[1].len(), 101);
        assert_eq!(versions[1].get(&7, &kept), Some(14));
        assert_eq!(versions[1].get(&101, &kept), None);
        let built = Dictionary::of(versions[1].entries(&kept), &kept);
        assert_eq!(built.len(), 101);
        assert_eq!(built.get(&7, &kept), Some(14));
        assert_eq!(built.get(&101, &kept), None);
        let entries = built.entries(&kept);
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
        let kept = Kept::new();
        let mut dictionary = Dictionary::new();
        for key in 0..20 {
            dictionary = dictionary.insert(Same(key), key, &kept);
        }
        let before = dictionary;
        dictionary = dictionary.insert(Same(3), 30, &kept);
        assert_eq!(dictionary.len(), 20);
        assert_eq!(dictionary.get(&Same(3), &kept), Some(30));
        assert_eq!(before.get(&Same(3), &kept), Some(3));
        assert_eq!(dictionary.get(&Same(20), &kept), None);
        assert_eq!(dictionary.entries(&kept)[19], (Same(19), 19));
        let built = Dictionary::of(dictionary.entries(&kept), &kept);
        assert_eq!(built.get(&Same(3), &kept), Some(30));
        assert_eq!(built.entries(&kept), dictionary.entries(&kept));
        let fewer = dictionary.remove(&Same(3), &kept);
        assert_eq!(fewer.get(&Same(3), &kept), None);
        assert_eq!(fewer.len(), 19);
        assert_eq!(dictionary.get(&Same(3), &kept), Some(30));
    }
}
