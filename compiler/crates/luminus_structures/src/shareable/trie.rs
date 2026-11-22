//! The hash array mapped trie (Bagwell, "Ideal hash trees", 2001) of
//! `Dictionary` and of the `FrozenMap` of a run's region, written once,
//! generic over where its nodes live (`TrieNode`).
//!
//! A node is a bitmap of which of 32 slots of five bits of the hash are
//! taken, and the slots taken, each an entry or a node, in a slice made
//! once and never changed. Past the 64 bits of the hash a node holds keys
//! of one hash, in no order of slots. An insert makes a slice for each
//! node on the path to its key, which is all it makes: the map before
//! stays readable, and shares every other node with the map after.
//!
//! Where the slices live is the one thing the two users differ in, so
//! each declares its own node, and the walks here are written against
//! `TrieNode`:
//!
//! - `KeptNode` (`kept.rs`): arrays of a `Kept`, a `Copy` handle each,
//!   read through the store and written by `&Kept`;
//! - `FrozenNode` (`luminus_rules`, `runs/frozen.rs`): slices frozen for
//!   a lifetime `'run` by a run's region, read as they are and written
//!   by the region.
//!
//! A node is a concrete type of its user and not a projection of a
//! marker, so a map is as variant in its lifetimes and its types as the
//! slices it holds. The walks are monomorphized for each, so neither
//! pays for the other: a read is the loop of nodes and the one read of a
//! slice that the node makes, an insert the slices it makes.
//!
//! Time: a read O(log32 n) nodes; an insert copies up to 32 slots of each
//! node on its path, O(32 log32 n). Space: those slices for each insert.

use std::hash::{BuildHasher, Hash};

use crate::WordBuildHasher;

/// The bits of the hash a node reads.
pub const BITS: u32 = 5;

/// A node of a trie from `Key` to `Value`: a bitmap of which of the 32
/// slots of five bits of the hash are taken, and a slice of the slots
/// taken, kept where the node says. A node past the 64 bits of the hash
/// holds keys of one hash, with no bitmap.
pub trait TrieNode: Copy {
    type Key: Copy;
    type Value: Copy;

    /// A handle to a slice of slots, never changed.
    type Slice: Copy;

    /// What a slice is read through: the store that holds it, or nothing.
    type Reader: ?Sized;

    /// The node of no slot.
    fn empty() -> Self;

    /// The node with `slice` for the slots of `bitmap`.
    fn with(bitmap: u32, slice: Self::Slice) -> Self;

    fn bitmap(&self) -> u32;

    fn slice(&self) -> Self::Slice;

    /// The slots of the node.
    fn children<'a>(&self, reader: &'a Self::Reader) -> &'a [Slot<Self::Key, Self::Value, Self>];
}

/// What makes the slices of a node.
pub trait Writer<N: TrieNode>: Copy {
    /// What reads the slices this writes.
    fn reader(&self) -> &N::Reader;

    /// A slice of `slots`, in order. The iterator may read slices of the
    /// store.
    fn make(self, slots: impl IntoIterator<Item = Slot<N::Key, N::Value, N>>) -> N::Slice;

    /// `slice`, then `slot`.
    fn appended(self, slice: N::Slice, slot: Slot<N::Key, N::Value, N>) -> N::Slice;
}

/// A slot of a node: an entry or a node. Made by the walks of a trie
/// alone.
pub enum Slot<K, V, N> {
    Entry { hash: u64, key: K, value: V },
    Node(N),
}

impl<K: Copy, V: Copy, N: Copy> Clone for Slot<K, V, N> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<K: Copy, V: Copy, N: Copy> Copy for Slot<K, V, N> {}

/// A map made of nodes `N`, never changed: an insert gives another map.
pub struct Trie<N> {
    pub(super) root: N,
    pub(super) length: u32,
}

impl<N: Copy> Clone for Trie<N> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<N: Copy> Copy for Trie<N> {}

impl<N: TrieNode> Default for Trie<N> {
    fn default() -> Self {
        Trie {
            root: N::empty(),
            length: 0,
        }
    }
}

impl<N> std::fmt::Debug for Trie<N> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "Trie({})", self.length)
    }
}

/// The hash of a key, as every trie takes it.
#[inline]
pub(super) fn hash_of<K: Hash>(key: &K) -> u64 {
    WordBuildHasher::default().hash_one(key)
}

impl<N> Trie<N> {
    #[must_use]
    pub fn len(self) -> usize {
        self.length as usize
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.length == 0
    }
}

impl<K: Copy + Eq + Hash, V: Copy, N: TrieNode<Key = K, Value = V>> Trie<N> {
    /// The value of `key`, where it has one, read through `reader`.
    #[inline]
    pub fn get(self, reader: &N::Reader, key: &K) -> Option<V> {
        self.get_hashed(reader, hash_of(key), key)
    }

    /// As `get`, for a key whose hash the caller gives, the same every
    /// time for the key.
    #[inline]
    pub fn get_hashed(self, reader: &N::Reader, hash: u64, key: &K) -> Option<V> {
        let mut node = self.root;
        let mut shift = 0;
        loop {
            let children = node.children(reader);
            let slot = if shift >= u64::BITS {
                children
                    .iter()
                    .find(|slot| matches!(slot, Slot::Entry { key: kept, .. } if kept == key))?
            } else {
                let bit = 1u32 << ((hash >> shift) & 31);
                if node.bitmap() & bit == 0 {
                    return None;
                }
                &children[(node.bitmap() & (bit - 1)).count_ones() as usize]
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

    /// The map with `value` for `key`, in place of any it had, its new
    /// slices made by `writer`.
    #[must_use]
    #[inline]
    pub fn insert(self, writer: impl Writer<N>, key: K, value: V) -> Self {
        self.insert_hashed(writer, hash_of(&key), key, value)
    }

    /// As `insert`, for a key whose hash the caller gives, the same every
    /// time for the key.
    #[must_use]
    #[inline]
    pub fn insert_hashed(self, writer: impl Writer<N>, hash: u64, key: K, value: V) -> Self {
        let (root, added) = Self::inserted(writer, self.root, 0, (hash, key, value));
        Trie {
            root,
            length: self.length + u32::from(added),
        }
    }

    /// `node` at `shift` with the entry in, and whether its key is new.
    /// Recursion: one level for each five bits of the hash, at most 14.
    #[inline]
    fn inserted(
        writer: impl Writer<N>,
        node: N,
        shift: u32,
        (hash, key, value): (u64, K, V),
    ) -> (N, bool) {
        let entry = Slot::Entry { hash, key, value };
        let children = node.children(writer.reader());
        if shift >= u64::BITS {
            let found = children
                .iter()
                .position(|slot| matches!(slot, Slot::Entry { key: kept, .. } if *kept == key));
            return match found {
                Some(at) => (
                    N::with(node.bitmap(), replaced(writer, node, at, entry)),
                    false,
                ),
                None => (
                    N::with(node.bitmap(), writer.appended(node.slice(), entry)),
                    true,
                ),
            };
        }
        let bit = 1u32 << ((hash >> shift) & 31);
        let at = (node.bitmap() & (bit - 1)).count_ones() as usize;
        if node.bitmap() & bit == 0 {
            let children = if at == children.len() {
                writer.appended(node.slice(), entry)
            } else {
                writer.make(
                    children[..at]
                        .iter()
                        .copied()
                        .chain([entry])
                        .chain(children[at..].iter().copied()),
                )
            };
            return (N::with(node.bitmap() | bit, children), true);
        }
        let (slot, added) = match children[at] {
            Slot::Entry { key: kept, .. } if kept == key => (entry, false),
            Slot::Entry {
                hash: other_hash,
                key: other,
                value: other_value,
            } => {
                let (below, _) = Self::inserted(
                    writer,
                    N::empty(),
                    shift + BITS,
                    (other_hash, other, other_value),
                );
                let (below, _) = Self::inserted(writer, below, shift + BITS, (hash, key, value));
                (Slot::Node(below), true)
            }
            Slot::Node(below) => {
                let (below, added) =
                    Self::inserted(writer, below, shift + BITS, (hash, key, value));
                (Slot::Node(below), added)
            }
        };
        (
            N::with(node.bitmap(), replaced(writer, node, at, slot)),
            added,
        )
    }
}

/// The slots of `node` with `slot` at `at`, made by `writer`.
#[inline]
pub(super) fn replaced<N: TrieNode>(
    writer: impl Writer<N>,
    node: N,
    at: usize,
    slot: Slot<N::Key, N::Value, N>,
) -> N::Slice {
    let items = node.children(writer.reader());
    writer.make(
        items
            .iter()
            .enumerate()
            .map(|(index, kept)| if index == at { slot } else { *kept }),
    )
}
