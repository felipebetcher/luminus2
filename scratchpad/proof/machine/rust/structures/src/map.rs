//! A map, a set, and a table that makes equal things one handle.
//!
//! They wrap the standard hash map, and offer lookup, insertion and
//! removal and no iteration: an answer that followed the order of a map
//! would follow the hash of its keys. What must be walked in order is
//! kept in a `Table` beside it.
//!
//! Time: O(1) expected for each operation. Space: the entries.

#![allow(clippy::disallowed_types)]

use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::hash::Hash;

use crate::Hashed;
use crate::table::{Id, Table};

#[derive(Clone)]
pub struct Map<K, V>(HashMap<K, V, Hashed>);

impl<K: Eq + Hash, V> Map<K, V> {
    pub fn new() -> Self {
        Map(HashMap::default())
    }

    pub fn get(&self, key: &K) -> Option<&V> {
        self.0.get(key)
    }

    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        self.0.get_mut(key)
    }

    pub fn contains(&self, key: &K) -> bool {
        self.0.contains_key(key)
    }

    /// Puts `value` at `key`, and gives back what was there.
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.0.insert(key, value)
    }

    pub fn remove(&mut self, key: &K) -> Option<V> {
        self.0.remove(key)
    }

    /// The value at `key`, made by `make` where there is none.
    pub fn or_insert_with(&mut self, key: K, make: impl FnOnce() -> V) -> &mut V {
        self.0.entry(key).or_insert_with(make)
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl<K: Eq + Hash, V> Default for Map<K, V> {
    fn default() -> Self {
        Map::new()
    }
}

pub struct Set<K>(Map<K, ()>);

impl<K: Eq + Hash> Set<K> {
    pub fn new() -> Self {
        Set(Map::new())
    }

    /// Whether `key` was not there before.
    pub fn insert(&mut self, key: K) -> bool {
        self.0.insert(key, ()).is_none()
    }

    pub fn contains(&self, key: &K) -> bool {
        self.0.contains(key)
    }

    pub fn remove(&mut self, key: &K) -> bool {
        self.0.remove(key).is_some()
    }
}

impl<K: Eq + Hash> Default for Set<K> {
    fn default() -> Self {
        Set::new()
    }
}

/// Equal things are one handle: each is kept once, in the order first
/// met.
pub struct Intern<T> {
    things: Table<T>,
    handles: Map<T, Id<T>>,
}

impl<T: Clone + Eq + Hash> Intern<T> {
    pub fn new() -> Self {
        Intern {
            things: Table::new(),
            handles: Map::new(),
        }
    }

    pub fn intern(&mut self, thing: T) -> Id<T> {
        match self.handles.0.entry(thing) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(entry) => {
                let id = self.things.push(entry.key().clone());
                entry.insert(id);
                id
            }
        }
    }

    pub fn find(&self, thing: &T) -> Option<Id<T>> {
        self.handles.get(thing).copied()
    }

    pub fn get(&self, id: Id<T>) -> &T {
        self.things.get(id)
    }

    pub fn len(&self) -> usize {
        self.things.len()
    }

    pub fn is_empty(&self) -> bool {
        self.things.is_empty()
    }
}

impl<T: Clone + Eq + Hash> Default for Intern<T> {
    fn default() -> Self {
        Intern::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_things_are_one_handle() {
        let mut intern = Intern::new();
        let a = intern.intern((1, 2));
        let b = intern.intern((3, 4));
        assert_eq!(intern.intern((1, 2)), a);
        assert_ne!(a, b);
        assert_eq!(*intern.get(b), (3, 4));
        assert_eq!(intern.find(&(5, 6)), None);
    }

    #[test]
    fn a_map_gives_back_what_it_held() {
        let mut map = Map::new();
        assert_eq!(map.insert(1, "a"), None);
        assert_eq!(map.insert(1, "b"), Some("a"));
        assert_eq!(map.remove(&1), Some("b"));
        assert!(map.is_empty());
    }
}
