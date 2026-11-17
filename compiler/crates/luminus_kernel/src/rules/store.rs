//! The kinds of what the region keeps, each with the one way it
//! changes. A table grows: a node is added and none is changed. A cell
//! is filled, and the trail takes the filling back. An answer is kept.
//! What takes back is the attempt alone (`Undo`): a rule adds, fills
//! and keeps, and what it did is undone for it where its attempt
//! fails. So a field of one of these types cannot be put in a state its
//! kind does not have, whoever holds it.
//!
//! Time: each change is O(1), amortized for a table that grows.

use std::hash::Hash;
use std::ops::Deref;

use luminus_structures::{Id, Memo, Table};

use crate::rules::value::{Fills, Undo};

/// A table that only grows.
pub(crate) struct Grows<T>(Table<T>);

impl<T> Default for Grows<T> {
    fn default() -> Self {
        Self(Table::new())
    }
}

impl<T> Deref for Grows<T> {
    type Target = Table<T>;

    fn deref(&self) -> &Table<T> {
        &self.0
    }
}

impl<T> Grows<T> {
    /// Adds a node.
    pub(crate) fn push(&mut self, value: T) -> Id<T> {
        self.0.push(value)
    }

    /// The table, for the attempt that takes back.
    pub(crate) fn undone(&mut self, _by: &Undo) -> &mut Table<T> {
        &mut self.0
    }
}

/// A table of cells: a node is added, and a node is filled again by
/// whoever notes it on the trail.
pub(crate) struct Cells<T>(Table<T>);

impl<T> Default for Cells<T> {
    fn default() -> Self {
        Self(Table::new())
    }
}

impl<T> Deref for Cells<T> {
    type Target = Table<T>;

    fn deref(&self) -> &Table<T> {
        &self.0
    }
}

impl<T> Cells<T> {
    /// Adds a cell.
    pub(crate) fn push(&mut self, value: T) -> Id<T> {
        self.0.push(value)
    }

    /// The table, for the region that fills a cell and notes it.
    pub(crate) fn filled(&mut self, _by: &Fills) -> &mut Table<T> {
        &mut self.0
    }

    /// The table, for the attempt that takes back.
    pub(crate) fn undone(&mut self, _by: &Undo) -> &mut Table<T> {
        &mut self.0
    }
}

/// Answers kept: one is added, and none is changed.
pub(crate) struct Kept<K, V>(Memo<K, V>);

impl<K: Copy + Eq + Hash, V: Copy> Default for Kept<K, V> {
    fn default() -> Self {
        Self(Memo::new())
    }
}

impl<K, V> Deref for Kept<K, V> {
    type Target = Memo<K, V>;

    fn deref(&self) -> &Memo<K, V> {
        &self.0
    }
}

impl<K: Copy + Eq + Hash, V: Copy> Kept<K, V> {
    /// Keeps an answer.
    pub(crate) fn insert(&mut self, key: K, answer: V) {
        self.0.insert(key, answer);
    }

    /// Keeps an answer that holds since a place of the answers.
    pub(crate) fn insert_since(&mut self, key: K, answer: V, floor: usize) {
        self.0.insert_since(key, answer, floor);
    }

    /// The answers, for the attempt that takes back.
    pub(crate) fn undone(&mut self, _by: &Undo) -> &mut Memo<K, V> {
        &mut self.0
    }
}

/// A list that only grows.
pub(crate) struct Listed<T>(Vec<T>);

impl<T> Default for Listed<T> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<T> Deref for Listed<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.0
    }
}

impl<T> Listed<T> {
    /// Adds one.
    pub(crate) fn push(&mut self, value: T) {
        self.0.push(value);
    }

    /// Adds each.
    pub(crate) fn extend_from_slice(&mut self, values: &[T])
    where
        T: Clone,
    {
        self.0.extend_from_slice(values);
    }

    /// Adds each.
    pub(crate) fn extend(&mut self, values: impl IntoIterator<Item = T>) {
        self.0.extend(values);
    }

    /// The list, for the attempt that takes back.
    pub(crate) fn undone(&mut self, _by: &Undo) -> &mut Vec<T> {
        &mut self.0
    }
}
