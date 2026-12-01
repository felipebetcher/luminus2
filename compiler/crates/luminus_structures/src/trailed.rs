//! What a checkpoint takes back: a trail of the changes made while one
//! is open, each kept with what it undoes, and undone back to a mark,
//! last first, as the trail of a Prolog machine is (Warren, 1983). With
//! no checkpoint open nothing is kept. `Trail` is the trail of any
//! table, whose changes it names; `TrailedMap` is a map over one, and
//! `TrailedRows` a list of rows each changed in place.
//!
//! **What it guarantees.** After `back(mark)` a table holds what it held
//! at `mark`, and after `commit(mark)` what it holds now, at any nesting
//! of marks, the innermost ended first. A mark is moved into the one call
//! that ends it, so none is ended twice. A `TrailedMap` is
//! changed only through what trails and lends no value to change in
//! place, so no change escapes the trail (`tests/trailed.rs`).
//!
//! Time: O(1) to record a change, to mark and to commit; going back
//! O(the changes made since its mark). Space: one entry on the trail for
//! each change made under a checkpoint; none once the outermost commits.

use crate::Map;

/// The changes made to a table while a checkpoint is open, each as what
/// undoes it.
pub struct Trail<U> {
    changes: Vec<U>,
    marks: u32,
}

/// Where a trail stood at a checkpoint (`Trail::mark`), ended by moving
/// it into `back` or `commit`.
#[derive(Debug)]
#[must_use]
pub struct TrailMark(usize);

impl<U> Default for Trail<U> {
    fn default() -> Self {
        Self::new()
    }
}

impl<U> Trail<U> {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            changes: Vec::new(),
            marks: 0,
        }
    }

    /// Whether a checkpoint is open.
    #[must_use]
    pub const fn is_marked(&self) -> bool {
        self.marks > 0
    }

    /// Keeps what undoes a change, where a checkpoint is open. O(1).
    pub fn record(&mut self, undo: impl FnOnce() -> U) {
        if self.marks > 0 {
            self.changes.push(undo());
        }
    }

    /// From here to the matching `back` or `commit`, each change is
    /// kept. O(1).
    pub fn mark(&mut self) -> TrailMark {
        self.marks += 1;
        TrailMark(self.changes.len())
    }

    /// Hands `undo` each change made since a mark, last first. O(the
    /// changes since).
    ///
    /// # Panics
    ///
    /// Where no checkpoint is open.
    pub fn back(&mut self, mark: TrailMark, mut undo: impl FnMut(U)) {
        assert!(self.marks > 0, "a trail goes back to a mark that is open");
        while self.changes.len() > mark.0 {
            let change = self.changes.pop().expect("a change past the mark");
            undo(change);
        }
        self.close();
    }

    /// Keeps each change made since a mark.
    ///
    /// # Panics
    ///
    /// Where no checkpoint is open.
    pub fn commit(&mut self, _: TrailMark) {
        assert!(self.marks > 0, "a trail commits a mark that is open");
        self.close();
    }

    fn close(&mut self) {
        self.marks -= 1;
        if self.marks == 0 {
            self.changes.clear();
        }
    }
}

/// A map whose changes a checkpoint takes back.
pub struct TrailedMap<K, V> {
    map: Map<K, V>,
    trail: Trail<(K, Option<V>)>,
}

impl<K: Copy + Eq + std::hash::Hash, V> Default for TrailedMap<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Copy + Eq + std::hash::Hash, V> TrailedMap<K, V> {
    #[must_use]
    pub fn new() -> Self {
        Self {
            map: Map::default(),
            trail: Trail::new(),
        }
    }

    #[must_use]
    pub fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: std::borrow::Borrow<Q>,
        Q: std::hash::Hash + Eq + ?Sized,
    {
        self.map.get(key)
    }

    #[must_use]
    pub fn contains_key<Q>(&self, key: &Q) -> bool
    where
        K: std::borrow::Borrow<Q>,
        Q: std::hash::Hash + Eq + ?Sized,
    {
        self.map.contains_key(key)
    }

    /// The entries, in the order of the map (`Map`).
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.map.iter()
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.map.values()
    }

    pub fn insert(&mut self, key: K, value: V) {
        let before = self.map.insert(key, value);
        if self.trail.is_marked() {
            self.trail.record(|| (key, before));
        }
    }

    /// Inserts, and answers what the key held.
    pub fn replace(&mut self, key: K, value: V) -> Option<V>
    where
        V: Clone,
    {
        let before = self.map.insert(key, value);
        if self.trail.is_marked() {
            self.trail.record(|| (key, before.clone()));
        }
        before
    }

    /// Inserts where the key holds nothing yet.
    pub fn insert_absent(&mut self, key: K, value: impl FnOnce() -> V) {
        if !self.map.contains_key(&key) {
            self.insert(key, value());
        }
    }

    /// Removes a key, and answers what it held.
    pub fn remove(&mut self, key: &K) -> Option<V>
    where
        V: Clone,
    {
        let before = self.map.remove(key);
        if self.trail.is_marked() && before.is_some() {
            self.trail.record(|| (*key, before.clone()));
        }
        before
    }

    /// Empties the map.
    ///
    /// # Panics
    ///
    /// Where a checkpoint is open: what going back must restore would be
    /// lost.
    pub fn clear(&mut self) {
        assert!(
            !self.trail.is_marked(),
            "a map is cleared where no checkpoint is open"
        );
        self.map.clear();
    }

    /// From here to the matching `back` or `commit`, each change is
    /// kept. O(1).
    pub fn mark(&mut self) -> TrailMark {
        self.trail.mark()
    }

    /// Undoes each change made since a mark. O(the changes since).
    pub fn back(&mut self, mark: TrailMark) {
        let map = &mut self.map;
        self.trail.back(mark, |(key, before)| {
            match before {
                Some(value) => map.insert(key, value),
                None => map.remove(&key),
            };
        });
    }

    /// Keeps each change made since a mark.
    pub fn commit(&mut self, mark: TrailMark) {
        self.trail.commit(mark);
    }
}

/// How a change made to a row in place is undone: the change keeps what
/// it overwrote, and gives it back to the row.
pub trait Undo<T> {
    fn undo(self, row: &mut T);
}

/// A change of a list of rows, as what undoes it.
enum RowChange<T, C> {
    Pushed,
    Popped(T),
    Changed(usize, C),
}

/// A list of rows, pushed, popped and changed in place, whose changes a
/// checkpoint takes back. A change in place names what it overwrote
/// (`Undo`), so going back costs what changed, never the size of a row
/// or of the list.
pub struct TrailedRows<T, C> {
    rows: Vec<T>,
    trail: Trail<RowChange<T, C>>,
}

impl<T, C> Default for TrailedRows<T, C> {
    fn default() -> Self {
        Self {
            rows: Vec::new(),
            trail: Trail::new(),
        }
    }
}

impl<T, C> std::ops::Deref for TrailedRows<T, C> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.rows
    }
}

impl<T, C: Undo<T>> TrailedRows<T, C> {
    pub fn push(&mut self, row: T) {
        self.rows.push(row);
        self.trail.record(|| RowChange::Pushed);
    }

    /// Takes off the rows past the first `length`. O(the rows taken off).
    pub fn truncate(&mut self, length: usize) {
        while self.rows.len() > length {
            let row = self.rows.pop().expect("a row past the length");
            if self.trail.is_marked() {
                self.trail.record(|| RowChange::Popped(row));
            }
        }
    }

    /// Changes the row at `at` by `change`, which answers what undoes it.
    pub fn change<R>(&mut self, at: usize, change: impl FnOnce(&mut T) -> (R, C)) -> R {
        let (answer, undo) = change(&mut self.rows[at]);
        self.trail.record(|| RowChange::Changed(at, undo));
        answer
    }

    pub fn mark(&mut self) -> TrailMark {
        self.trail.mark()
    }

    /// Undoes each change made since a mark, last first. O(the changes
    /// since).
    pub fn back(&mut self, mark: TrailMark) {
        let rows = &mut self.rows;
        self.trail.back(mark, |change| match change {
            RowChange::Pushed => {
                rows.pop();
            }
            RowChange::Popped(row) => rows.push(row),
            RowChange::Changed(at, undo) => undo.undo(&mut rows[at]),
        });
    }

    pub fn commit(&mut self, mark: TrailMark) {
        self.trail.commit(mark);
    }
}
