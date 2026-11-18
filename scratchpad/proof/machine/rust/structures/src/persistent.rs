//! A map that is never changed: adding a key gives another map, which
//! shares all but one path with the first (a hash array mapped trie,
//! Bagwell, "Ideal hash trees", 2001). A map is a handle to its root, so
//! keeping one for later copies a word.
//!
//! Nodes are kept in an arena and never freed: a map made is a map kept.
//!
//! Time: a lookup reads one node for each five bits of the hash that the
//! keys share, O(log32 of the keys); an insertion copies those nodes and
//! no other. Space: the nodes each insertion copies.

use std::hash::{BuildHasher, Hash};

use crate::{Hashed, Id, Table};

const BITS: u32 = 5;
const LEVELS: u32 = 64 / BITS;

/// A node of a map, in the arena.
pub enum Node<K, V> {
    /// Children by five bits of the hash, kept dense behind a bitmap.
    Branch {
        bitmap: u32,
        children: Vec<Id<Node<K, V>>>,
    },
    /// The entries whose hashes agree on every bit read so far.
    Leaf { hash: u64, entries: Vec<(K, V)> },
}

/// A map: the handle of its root, or none for the empty map.
pub struct Persistent<K, V> {
    nodes: Table<Node<K, V>>,
}

pub type Root<K, V> = Option<Id<Node<K, V>>>;

impl<K: Copy + Eq + Hash, V: Copy> Persistent<K, V> {
    pub fn new() -> Self {
        Persistent {
            nodes: Table::new(),
        }
    }

    fn hash(key: &K) -> u64 {
        Hashed::default().hash_one(key)
    }

    fn slot(hash: u64, level: u32) -> u32 {
        ((hash >> (level * BITS)) & 31) as u32
    }

    fn node(&self, id: Id<Node<K, V>>) -> &Node<K, V> {
        self.nodes.get(id)
    }

    fn push(&mut self, node: Node<K, V>) -> Id<Node<K, V>> {
        self.nodes.push(node)
    }

    pub fn get(&self, root: Root<K, V>, key: K) -> Option<V> {
        let hash = Self::hash(&key);
        let mut at = root?;
        let mut level = 0;
        loop {
            match self.node(at) {
                Node::Leaf { entries, .. } => {
                    return entries
                        .iter()
                        .find(|(entry, _)| *entry == key)
                        .map(|(_, value)| *value);
                }
                Node::Branch { bitmap, children } => {
                    let bit = 1 << Self::slot(hash, level);
                    if bitmap & bit == 0 {
                        return None;
                    }
                    at = children[(bitmap & (bit - 1)).count_ones() as usize];
                    level += 1;
                }
            }
        }
    }

    /// The map with `key` at `value`.
    pub fn insert(&mut self, root: Root<K, V>, key: K, value: V) -> Root<K, V> {
        let hash = Self::hash(&key);
        Some(self.insert_at(root, hash, key, value, 0))
    }

    fn insert_at(
        &mut self,
        at: Root<K, V>,
        hash: u64,
        key: K,
        value: V,
        level: u32,
    ) -> Id<Node<K, V>> {
        let Some(at) = at else {
            return self.push(Node::Leaf {
                hash,
                entries: vec![(key, value)],
            });
        };
        match self.node(at) {
            Node::Leaf {
                hash: held,
                entries,
            } => {
                if *held == hash || level >= LEVELS {
                    let mut entries: Vec<(K, V)> = entries
                        .iter()
                        .copied()
                        .filter(|(entry, _)| *entry != key)
                        .collect();
                    entries.push((key, value));
                    let held = *held;
                    return self.push(Node::Leaf {
                        hash: held,
                        entries,
                    });
                }
                // Two hashes: a branch that holds the old leaf, and the new key below it.
                let held = *held;
                let bit = 1u32 << Self::slot(held, level);
                let branch = self.push(Node::Branch {
                    bitmap: bit,
                    children: vec![at],
                });
                self.insert_at(Some(branch), hash, key, value, level)
            }
            Node::Branch { bitmap, children } => {
                let (bitmap, mut children) = (*bitmap, children.clone());
                let bit = 1u32 << Self::slot(hash, level);
                let index = (bitmap & (bit - 1)).count_ones() as usize;
                if bitmap & bit == 0 {
                    let leaf = self.push(Node::Leaf {
                        hash,
                        entries: vec![(key, value)],
                    });
                    children.insert(index, leaf);
                    self.push(Node::Branch {
                        bitmap: bitmap | bit,
                        children,
                    })
                } else {
                    children[index] =
                        self.insert_at(Some(children[index]), hash, key, value, level + 1);
                    self.push(Node::Branch { bitmap, children })
                }
            }
        }
    }
}

impl<K: Copy + Eq + Hash, V: Copy> Default for Persistent<K, V> {
    fn default() -> Self {
        Persistent::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_map_added_to_is_another_map() {
        let mut maps = Persistent::new();
        let mut roots = vec![None];
        for n in 0..2000u32 {
            let root = maps.insert(*roots.last().unwrap(), n, n * 2);
            roots.push(root);
        }
        for (count, root) in roots.iter().enumerate() {
            for n in [0u32, 1, 999, 1999] {
                let expected = (n < count as u32).then_some(n * 2);
                assert_eq!(maps.get(*root, n), expected, "map of {count}, key {n}");
            }
        }
        let replaced = maps.insert(roots[10], 3, 7);
        assert_eq!(maps.get(replaced, 3), Some(7));
        assert_eq!(maps.get(roots[10], 3), Some(6));
    }
}
