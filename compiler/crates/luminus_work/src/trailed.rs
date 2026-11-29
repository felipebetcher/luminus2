//! A map whose changes a checkpoint takes back: each change made while a
//! checkpoint is open is kept on a trail with what the key held before,
//! and a rollback undoes the trail back to its mark, last first, as the
//! trail of a Prolog machine does (Warren, 1983). With no checkpoint open
//! nothing is trailed.
//!
//! **What it guarantees.** After `back(mark)` the map holds what it held
//! at `mark`, and after `commit` what it holds now, at any nesting of
//! marks, each ended once, the innermost first, as the check ends its
//! checkpoints (`luminus_typing`, `layer.rs`). The map is changed only
//! by `insert` and `remove`, which trail what the key held where a mark
//! is open, and lends no value to change in place, so no change escapes
//! the trail: the holdings of a binding, the members a binding leans on
//! and the binders a function calls through, each kept in one, come back
//! with the attempt that changed them (`tests/trailed.rs`).
//!
//! Time: O(1) expected to read and to change; a rollback O(the changes
//! made since its mark). Space: one entry for each key, and one on the
//! trail for each change made under a checkpoint.

use luminus_structures::Map;

/// A map whose changes a checkpoint takes back.
pub struct TrailedMap<K, V> {
    map: Map<K, V>,
    trail: Vec<(K, Option<V>)>,
    checkpoints: u32,
}

/// Where the trail stood at a checkpoint (`TrailedMap::mark`).
pub struct TrailMark(usize);

impl<K: Copy + Eq + std::hash::Hash, V> Default for TrailedMap<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Copy + Eq + std::hash::Hash, V> TrailedMap<K, V> {
    pub fn new() -> Self {
        Self {
            map: Map::default(),
            trail: Vec::new(),
            checkpoints: 0,
        }
    }

    pub fn get(&self, key: &K) -> Option<&V> {
        self.map.get(key)
    }

    pub fn insert(&mut self, key: K, value: V) {
        let before = self.map.insert(key, value);
        if self.checkpoints > 0 {
            self.trail.push((key, before));
        }
    }

    pub fn remove(&mut self, key: &K) -> Option<V>
    where
        V: Clone,
    {
        let before = self.map.remove(key);
        if self.checkpoints > 0 && before.is_some() {
            self.trail.push((*key, before.clone()));
        }
        before
    }

    /// From here to the matching `back` or `commit`, each change is
    /// trailed. O(1).
    pub fn mark(&mut self) -> TrailMark {
        self.checkpoints += 1;
        TrailMark(self.trail.len())
    }

    /// Undoes each change made since a mark. O(the changes since).
    pub fn back(&mut self, mark: TrailMark) {
        for (key, before) in self.trail.drain(mark.0..).rev() {
            match before {
                Some(value) => self.map.insert(key, value),
                None => self.map.remove(&key),
            };
        }
        self.close();
    }

    /// Keeps each change made since a mark.
    pub fn commit(&mut self) {
        self.close();
    }

    fn close(&mut self) {
        self.checkpoints -= 1;
        if self.checkpoints == 0 {
            self.trail.clear();
        }
    }
}
