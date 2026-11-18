//! Values made one id each: equal values get the same handle, and the
//! value is read back by it. The values are held in a table, and an
//! `InternTable` finds a value's handle by its hash.
//!
//! Time: O(1) expected to intern and to read. Space: each value once, and
//! what the `InternTable` holds for each.

use std::hash::{BuildHasher, Hash};

use crate::{Id, InternTable, Table, WordBuildHasher};

pub struct Interner<T> {
    values: Table<T>,
    handles: InternTable<T>,
}

impl<T: Eq + Hash> Interner<T> {
    #[must_use]
    pub fn new() -> Self {
        Self {
            values: Table::new(),
            handles: InternTable::new(),
        }
    }

    /// The handle of `value`, made where it has none.
    pub fn intern(&mut self, value: T) -> Id<T> {
        let hash = WordBuildHasher::default().hash_one(&value);
        let values = &self.values;
        if let Some(id) = self.handles.find(hash, |id| values[id] == value) {
            return id;
        }
        let id = self.values.push(value);
        self.handles.insert(hash, id);
        id
    }

    /// The handle of `value`, where it has one.
    pub fn find(&self, value: &T) -> Option<Id<T>> {
        let hash = WordBuildHasher::default().hash_one(value);
        self.handles.find(hash, |id| self.values[id] == *value)
    }

    #[must_use]
    pub fn get(&self, id: Id<T>) -> &T {
        &self.values[id]
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.values.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }
}

impl<T: Eq + Hash> Default for Interner<T> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_values_are_one_handle() {
        let mut interner = Interner::new();
        let a = interner.intern((1, 2));
        let b = interner.intern((3, 4));
        assert_eq!(interner.intern((1, 2)), a);
        assert_ne!(a, b);
        assert_eq!(*interner.get(b), (3, 4));
        assert_eq!(interner.find(&(5, 6)), None);
    }
}
