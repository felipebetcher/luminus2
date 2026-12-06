//! A map that is never changed: adding a key gives another map, which
//! shares all but one path with the first.
//!
//! A hash array mapped trie (Bagwell, "Ideal hash trees", 2001; Clojure's
//! `PersistentHashMap`): a node holds up to 32 children under five bits of
//! the hash of the key, kept dense behind a bitmap. So a map taken at one
//! point of a run is a value: it crosses threads with no lock, and what is
//! added after it is not seen through it.
//!
//! Time: a lookup reads one node for each five bits of the hash that the
//! keys share, O(log32 of the keys); an insertion copies those nodes and
//! no other. Space: an insertion adds the nodes it copies. Keys whose 64
//! bits of hash are equal share one leaf, searched in order.

use std::hash::{BuildHasher, Hash};
use std::sync::Arc;

use crate::WordBuildHasher;

// tidy(constant): the bits of a hash each level of the map reads
const BITS: u32 = 5;
const MASK: u64 = (1 << BITS) - 1;

enum Node<K, V> {
    Branch {
        bitmap: u32,
        children: Vec<Arc<Node<K, V>>>,
    },
    Leaf {
        hash: u64,
        entries: Vec<(K, V)>,
    },
}

pub struct PersistentMap<K, V> {
    root: Option<Arc<Node<K, V>>>,
}

impl<K, V> Clone for PersistentMap<K, V> {
    fn clone(&self) -> Self {
        Self {
            root: self.root.clone(),
        }
    }
}

impl<K, V> Default for PersistentMap<K, V> {
    fn default() -> Self {
        Self { root: None }
    }
}

fn slot(hash: u64, shift: u32) -> u32 {
    ((hash >> shift) & MASK) as u32
}

impl<K: Hash + Eq + Clone, V: Clone> PersistentMap<K, V> {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.root.is_none()
    }

    #[must_use]
    pub fn get(&self, key: &K) -> Option<&V> {
        let hash = WordBuildHasher::default().hash_one(key);
        let mut node = self.root.as_deref()?;
        let mut shift = 0;
        loop {
            match node {
                Node::Leaf { entries, .. } => {
                    return entries
                        .iter()
                        .find(|(held, _)| held == key)
                        .map(|(_, value)| value);
                }
                Node::Branch { bitmap, children } => {
                    let bit = 1u32 << slot(hash, shift);
                    if bitmap & bit == 0 {
                        return None;
                    }
                    node = &children[(bitmap & (bit - 1)).count_ones() as usize];
                    shift += BITS;
                }
            }
        }
    }

    /// The map that holds `value` at `key` and is this one elsewhere.
    #[must_use]
    pub fn with(&self, key: K, value: V) -> Self {
        let hash = WordBuildHasher::default().hash_one(&key);
        let root = match &self.root {
            None => Node::Leaf {
                hash,
                entries: vec![(key, value)],
            },
            Some(root) => Self::inserted(root, 0, hash, key, value),
        };
        Self {
            root: Some(Arc::new(root)),
        }
    }

    /// Whether two maps are one value: one insertion made both, or
    /// neither holds a key. O(1).
    #[must_use]
    pub fn same(&self, other: &Self) -> bool {
        match (&self.root, &other.root) {
            (Some(one), Some(other)) => Arc::ptr_eq(one, other),
            (None, None) => true,
            _ => false,
        }
    }

    /// Each key with its value, in no order, with a stack of its own.
    /// O(the keys and the nodes).
    pub fn entries(&self) -> impl Iterator<Item = &(K, V)> {
        let mut stack: Vec<&Node<K, V>> = self.root.as_deref().into_iter().collect();
        let mut leaf: std::slice::Iter<'_, (K, V)> = [].iter();
        std::iter::from_fn(move || {
            loop {
                if let Some(entry) = leaf.next() {
                    return Some(entry);
                }
                match stack.pop()? {
                    Node::Leaf { entries, .. } => leaf = entries.iter(),
                    Node::Branch { children, .. } => {
                        stack.extend(children.iter().map(|child| &**child));
                    }
                }
            }
        })
    }

    // tidy(bounded): one level for each five bits of a hash of 64, and one split at each
    fn inserted(node: &Arc<Node<K, V>>, shift: u32, hash: u64, key: K, value: V) -> Node<K, V> {
        match &**node {
            Node::Leaf {
                hash: held,
                entries,
            } if *held == hash || shift >= u64::BITS => {
                let mut entries = entries.clone();
                match entries.iter_mut().find(|(other, _)| *other == key) {
                    Some(entry) => entry.1 = value,
                    None => entries.push((key, value)),
                }
                Node::Leaf {
                    hash: *held,
                    entries,
                }
            }
            Node::Leaf { hash: held, .. } => {
                // Two leaves part where their hashes do: the one that
                // stands goes one level down, and the key after it.
                let above = Arc::new(Node::Branch {
                    bitmap: 1 << slot(*held, shift),
                    children: vec![Arc::clone(node)],
                });
                Self::inserted(&above, shift, hash, key, value)
            }
            Node::Branch { bitmap, children } => {
                let bit = 1u32 << slot(hash, shift);
                let place = (bitmap & (bit - 1)).count_ones() as usize;
                let mut children = children.clone();
                if bitmap & bit == 0 {
                    children.insert(
                        place,
                        Arc::new(Node::Leaf {
                            hash,
                            entries: vec![(key, value)],
                        }),
                    );
                } else {
                    let child = Self::inserted(&children[place], shift + BITS, hash, key, value);
                    children[place] = Arc::new(child);
                }
                Node::Branch {
                    bitmap: bitmap | bit,
                    children,
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::PersistentMap;

    #[test]
    fn a_map_keeps_what_it_held_when_a_key_is_added() {
        let mut maps = vec![PersistentMap::new()];
        for key in 0..2000u32 {
            let next = maps.last().expect("one map").with((key, key % 7), key);
            maps.push(next);
        }
        for (count, map) in maps.iter().enumerate() {
            for key in 0..2000u32 {
                let held = map.get(&(key, key % 7)).copied();
                assert_eq!(held, ((key as usize) < count).then_some(key));
            }
        }
        let last = maps.last().expect("one map").with((5, 5), 99);
        assert_eq!(last.get(&(5, 5)), Some(&99));
        assert_eq!(maps[2000].get(&(5, 5)), Some(&5));
        let mut entries: Vec<u32> = maps[2000].entries().map(|(_, value)| *value).collect();
        entries.sort_unstable();
        assert_eq!(entries, (0..2000).collect::<Vec<_>>());
        assert!(maps[2000].same(&maps[2000].clone()) && !maps[2000].same(&maps[1999]));
    }
}
