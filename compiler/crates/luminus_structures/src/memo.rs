//! A map of answers that can forget everything added since a mark.
//!
//! Whoever tries a piece of work and gives it up takes the length before,
//! and truncates to it after: the answers found on the way go with the
//! attempt. A lookup and an insertion are O(1) expected; a truncation is
//! O(1) for each answer it drops. Beside the map it keeps one key for each
//! answer, in the order they came.
//!
//! An answer may also grow stale without being wrong to forget: a class
//! found for a type before a variable of it was defined. Whoever asks
//! under such a definition reads only the answers kept since a floor, and
//! keeps a new one over the stale one (`get_since`, `insert_since`).
//!
//! Whoever renames or drops what the keys name asks again about each
//! answer added since a mark (`keep_since`): O(1) for each.

use std::collections::HashMap;
use std::hash::Hash;

use crate::WordBuildHasher;

pub struct Memo<K, V> {
    /// Each answer with its place in `order`.
    answers: HashMap<K, (V, u32), WordBuildHasher>,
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
        self.answers.get(&key).map(|(answer, _)| *answer)
    }

    /// The answer for a key, where it was kept once the memo held `floor`
    /// answers.
    #[must_use]
    pub fn get_since(&self, key: K, floor: usize) -> Option<V> {
        match self.answers.get(&key) {
            Some((answer, at)) if *at as usize >= floor => Some(*answer),
            _ => None,
        }
    }

    /// Keeps the answer for a key, over one kept before the memo held
    /// `floor` answers.
    pub fn insert_since(&mut self, key: K, answer: V, floor: usize) {
        let at = self.order.len() as u32;
        match self.answers.entry(key) {
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert((answer, at));
            }
            std::collections::hash_map::Entry::Occupied(mut entry) => {
                if entry.get().1 as usize >= floor {
                    return;
                }
                entry.insert((answer, at));
            }
        }
        self.order.push(key);
    }

    /// Keeps the answer for a key, unless the key has one.
    pub fn insert(&mut self, key: K, answer: V) {
        self.insert_since(key, answer, 0);
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.order.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.order.is_empty()
    }

    /// Asks again about every answer added after the memo held `length`
    /// of them, in their order: `kept` gives the key and the answer to
    /// keep in its place, or none to forget it. O(those answers).
    pub fn keep_since(&mut self, length: usize, mut kept: impl FnMut(K, V) -> Option<(K, V)>) {
        let tail: Vec<K> = self.order.drain(length.min(self.order.len())..).collect();
        // Every answer of the tail leaves before one comes back: a key
        // given back may be the key another answer of the tail had.
        let mut back = Vec::with_capacity(tail.len());
        for (offset, key) in tail.into_iter().enumerate() {
            // A key kept twice has its answer at its later place.
            if let Some(&(answer, at)) = self.answers.get(&key)
                && at as usize == length + offset
            {
                self.answers.remove(&key);
                back.extend(kept(key, answer));
            }
        }
        for (key, answer) in back {
            self.insert_since(key, answer, length);
        }
    }

    /// The keys of the answers added after the memo held `length` of
    /// them, with their answers.
    pub fn since(&self, length: usize) -> impl Iterator<Item = (K, V)> + '_ {
        self.order[length.min(self.order.len())..]
            .iter()
            .filter_map(|key| self.answers.get(key).map(|(answer, _)| (*key, *answer)))
    }

    /// Forgets every answer added after the memo held `length` of them.
    pub fn truncate(&mut self, length: usize) {
        for key in self.order.drain(length.min(self.order.len())..) {
            // A key kept twice has its stale answer forgotten with the
            // one kept over it.
            self.answers.remove(&key);
        }
    }
}

impl<K: Copy + Eq + Hash, V: Copy> Default for Memo<K, V> {
    fn default() -> Self {
        Self::new()
    }
}
