//! Maps that are never changed, in one arena: adding a key gives another
//! map, which shares all but one path with the first (a hash array mapped
//! trie, Bagwell, "Ideal hash trees", 2001). A map is a handle to its
//! root, so keeping one for later copies a word; it is read only through
//! the arena that made it. `PersistentMap` is the map that crosses
//! threads alone, each node held by an `Arc`.
//!
//! Nodes are kept in an arena and never freed: a map made is a map kept.
//! The children of every branch are slices of one shared vector, so
//! copying a branch appends its children there and allocates nothing of
//! its own; keys whose hashes agree on all 64 bits are a list.
//!
//! Time: a lookup reads one node for each five bits of the hash that the
//! keys share, O(log32 of the keys); an insertion copies those nodes and
//! no other. Space: the nodes and the children each insertion copies.

use std::hash::{BuildHasher, Hash};

use crate::{Id, Table, WordBuildHasher};

const BITS: u32 = 5;

/// A node of a map, in the arena.
pub enum MapNode<K, V> {
    /// Children by five bits of the hash, dense behind a bitmap, from
    /// `start` in the shared vector of children.
    Branch { bitmap: u32, start: u32 },
    /// A key and its value; `next` holds another key of the same hash.
    Leaf {
        hash: u64,
        key: K,
        value: V,
        next: Option<Id<MapNode<K, V>>>,
    },
}

/// A map: the handle of its root, or none for the empty map.
pub type MapRoot<K, V> = Option<Id<MapNode<K, V>>>;

pub struct PersistentMaps<K, V> {
    nodes: Table<MapNode<K, V>>,
    children: Vec<Id<MapNode<K, V>>>,
}

impl<K: Copy + Eq + Hash, V: Copy> PersistentMaps<K, V> {
    pub fn new() -> Self {
        PersistentMaps {
            nodes: Table::new(),
            children: Vec::new(),
        }
    }

    fn hash(key: &K) -> u64 {
        WordBuildHasher::default().hash_one(key)
    }

    fn slot(hash: u64, level: u32) -> u32 {
        ((hash >> (level * BITS)) & 31) as u32
    }

    pub fn get(&self, root: MapRoot<K, V>, key: K) -> Option<V> {
        let hash = Self::hash(&key);
        let mut at = root?;
        let mut level = 0;
        loop {
            match &self.nodes[at] {
                MapNode::Leaf {
                    hash: held,
                    key: found,
                    value,
                    next,
                } => {
                    if *held != hash {
                        return None;
                    }
                    if *found == key {
                        return Some(*value);
                    }
                    at = (*next)?;
                }
                MapNode::Branch { bitmap, start } => {
                    let bit = 1 << Self::slot(hash, level);
                    if bitmap & bit == 0 {
                        return None;
                    }
                    at =
                        self.children[*start as usize + (bitmap & (bit - 1)).count_ones() as usize];
                    level += 1;
                }
            }
        }
    }

    /// The map with `key` at `value`.
    pub fn insert(&mut self, root: MapRoot<K, V>, key: K, value: V) -> MapRoot<K, V> {
        let hash = Self::hash(&key);
        Some(self.insert_at(root, hash, key, value, 0))
    }

    /// The children of a branch, copied with `child` put at `index`, or
    /// put in there where `insert`.
    fn copied_children(
        &mut self,
        bitmap: u32,
        start: u32,
        index: usize,
        child: Id<MapNode<K, V>>,
        insert: bool,
    ) -> u32 {
        let count = bitmap.count_ones() as usize;
        let new_start = self.children.len();
        for at in 0..count {
            if at == index {
                self.children.push(child);
                if !insert {
                    continue;
                }
            }
            self.children.push(self.children[start as usize + at]);
        }
        if insert && index == count {
            self.children.push(child);
        }
        u32::try_from(new_start).expect("fewer than 2^32 children")
    }

    fn insert_at(
        &mut self,
        at: MapRoot<K, V>,
        hash: u64,
        key: K,
        value: V,
        level: u32,
    ) -> Id<MapNode<K, V>> {
        let Some(at) = at else {
            return self.nodes.push(MapNode::Leaf {
                hash,
                key,
                value,
                next: None,
            });
        };
        match self.nodes[at] {
            MapNode::Leaf { hash: held, .. } if held == hash || level * BITS >= 64 => {
                self.replace_in_list(Some(at), hash, key, value)
            }
            MapNode::Leaf { hash: held, .. } => {
                // Two hashes: a branch that holds the old leaf, then the new key in it.
                let start = u32::try_from(self.children.len()).expect("fewer than 2^32 children");
                self.children.push(at);
                let branch = self.nodes.push(MapNode::Branch {
                    bitmap: 1 << Self::slot(held, level),
                    start,
                });
                self.insert_at(Some(branch), hash, key, value, level)
            }
            MapNode::Branch { bitmap, start } => {
                let bit = 1u32 << Self::slot(hash, level);
                let index = (bitmap & (bit - 1)).count_ones() as usize;
                if bitmap & bit == 0 {
                    let leaf = self.nodes.push(MapNode::Leaf {
                        hash,
                        key,
                        value,
                        next: None,
                    });
                    let start = self.copied_children(bitmap, start, index, leaf, true);
                    self.nodes.push(MapNode::Branch {
                        bitmap: bitmap | bit,
                        start,
                    })
                } else {
                    let child = self.children[start as usize + index];
                    let child = self.insert_at(Some(child), hash, key, value, level + 1);
                    let start = self.copied_children(bitmap, start, index, child, false);
                    self.nodes.push(MapNode::Branch { bitmap, start })
                }
            }
        }
    }

    /// The list of keys of one hash, with `key` at `value`.
    fn replace_in_list(
        &mut self,
        at: MapRoot<K, V>,
        hash: u64,
        key: K,
        value: V,
    ) -> Id<MapNode<K, V>> {
        let Some(at) = at else {
            return self.nodes.push(MapNode::Leaf {
                hash,
                key,
                value,
                next: None,
            });
        };
        let MapNode::Leaf {
            key: held,
            value: kept,
            next,
            ..
        } = self.nodes[at]
        else {
            unreachable!("a list of leaves")
        };
        if held == key {
            return self.nodes.push(MapNode::Leaf {
                hash,
                key,
                value,
                next,
            });
        }
        let next = self.replace_in_list(next, hash, key, value);
        self.nodes.push(MapNode::Leaf {
            hash,
            key: held,
            value: kept,
            next: Some(next),
        })
    }
}

impl<K: Copy + Eq + Hash, V: Copy> Default for PersistentMaps<K, V> {
    fn default() -> Self {
        PersistentMaps::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_map_added_to_is_another_map() {
        let mut maps = PersistentMaps::new();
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
