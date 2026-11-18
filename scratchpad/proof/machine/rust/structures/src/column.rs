//! Values beside the values of a table: a value for some of the handles of
//! a `Table<K>`, read by the handle with no hash. It is grown to the
//! largest handle given a value, in blocks that never move.
//!
//! Time: O(1) to read; O(1) amortized to put a value, with the handles
//! below it that have none. Space: one slot for each handle up to the
//! largest given a value.

use crate::table::{Id, Table};

pub struct Column<K, V> {
    values: Table<Option<V>>,
    of: std::marker::PhantomData<fn() -> K>,
}

impl<K, V> Column<K, V> {
    pub fn new() -> Self {
        Column {
            values: Table::new(),
            of: std::marker::PhantomData,
        }
    }

    fn at(id: Id<K>) -> Id<Option<V>> {
        Id::new(id.index())
    }

    pub fn get(&self, id: Id<K>) -> Option<&V> {
        if id.index() >= self.values.len() {
            return None;
        }
        self.values.get(Self::at(id)).as_ref()
    }

    pub fn get_mut(&mut self, id: Id<K>) -> Option<&mut V> {
        if id.index() >= self.values.len() {
            return None;
        }
        self.values.get_mut(Self::at(id)).as_mut()
    }

    /// Puts `value` at `id`; the value there before is given back.
    pub fn insert(&mut self, id: Id<K>, value: V) -> Option<V> {
        while self.values.len() <= id.index() {
            self.values.push(None);
        }
        self.values.get_mut(Self::at(id)).replace(value)
    }
}

impl<K, V> Default for Column<K, V> {
    fn default() -> Self {
        Column::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_value_is_read_by_its_handle_and_others_are_none() {
        let mut column: Column<(), &str> = Column::new();
        assert_eq!(column.get(Id::new(3)), None);
        assert_eq!(column.insert(Id::new(3), "three"), None);
        assert_eq!(column.get(Id::new(3)), Some(&"three"));
        assert_eq!(column.get(Id::new(2)), None);
        assert_eq!(column.insert(Id::new(3), "again"), Some("three"));
    }
}
