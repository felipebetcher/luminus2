//! A map of answers that can forget everything added since a mark.
//!
//! Whoever tries a piece of work and gives it up takes the length before,
//! and truncates to it after: the answers found on the way go with the
//! attempt. A lookup and an insertion are O(1) expected; a truncation is
//! O(1) for each answer it drops. Beside the map it keeps one key for each
//! answer, in the order they came.

use std::collections::HashMap;
use std::hash::Hash;

use crate::WordBuildHasher;

pub struct Memo<K, V> {
    answers: HashMap<K, V, WordBuildHasher>,
    order: Vec<K>,
}

impl<K: Copy + Eq + Hash, V: Copy> Memo<K, V> {
    #[must_use]
    pub fn new() -> Self {
        Self {
            answers: HashMap::default(),
            order: Vec::new(),
        }
    }

    #[must_use]
    pub fn get(&self, key: K) -> Option<V> {
        self.answers.get(&key).copied()
    }

    /// Keeps the answer for a key, unless the key has one.
    pub fn insert(&mut self, key: K, answer: V) {
        if let std::collections::hash_map::Entry::Vacant(entry) = self.answers.entry(key) {
            entry.insert(answer);
            self.order.push(key);
        }
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.order.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.order.is_empty()
    }

    /// Forgets every answer added after the memo held `length` of them.
    pub fn truncate(&mut self, length: usize) {
        for key in self.order.drain(length.min(self.order.len())..) {
            self.answers.remove(&key);
        }
    }

    /// Forgets every answer and keeps the memory.
    pub fn clear(&mut self) {
        self.answers.clear();
        self.order.clear();
    }
}

impl<K: Copy + Eq + Hash, V: Copy> Default for Memo<K, V> {
    fn default() -> Self {
        Self::new()
    }
}
