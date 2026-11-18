//! A table whose values can be taken out, known by typed handles; the
//! next value put in takes the place freed last.
//!
//! Time: O(1) for each operation; O(the places) to list the handles.
//! Space: one place for each value in at once, at most.

use crate::{Id, Table};

/// A table whose values can be taken out; the next value put in takes
/// the place freed last.
pub struct Slots<T> {
    values: Table<Option<T>>,
    free: Vec<Id<T>>,
    live: usize,
}

impl<T> Slots<T> {
    pub fn new() -> Self {
        Slots {
            values: Table::new(),
            free: Vec::new(),
            live: 0,
        }
    }

    pub fn insert(&mut self, value: T) -> Id<T> {
        self.live += 1;
        match self.free.pop() {
            Some(id) => {
                self.values[Id::from_index(id.index())] = Some(value);
                id
            }
            None => Id::from_index(self.values.push(Some(value)).index()),
        }
    }

    pub fn remove(&mut self, id: Id<T>) -> Option<T> {
        let value = self.values.get_mut(Id::from_index(id.index()))?.take();
        if value.is_some() {
            self.free.push(id);
            self.live -= 1;
        }
        value
    }

    pub fn get(&self, id: Id<T>) -> Option<&T> {
        self.values.get(Id::from_index(id.index()))?.as_ref()
    }

    pub fn get_mut(&mut self, id: Id<T>) -> Option<&mut T> {
        self.values.get_mut(Id::from_index(id.index()))?.as_mut()
    }

    /// Puts `value` back at `id`, which must be free: a value taken out
    /// and given back keeps its handle.
    pub fn restore(&mut self, id: Id<T>, value: T) {
        let slot = &mut self.values[Id::from_index(id.index())];
        assert!(
            slot.is_none(),
            "a value is put back only where it was taken"
        );
        *slot = Some(value);
        self.free.retain(|free| *free != id);
        self.live += 1;
    }

    pub fn len(&self) -> usize {
        self.live
    }

    /// The handles of the values in, in the order of their places.
    pub fn ids(&self) -> impl Iterator<Item = Id<T>> + '_ {
        (0..self.values.len())
            .filter(|index| self.values[Id::from_index(*index)].is_some())
            .map(Id::from_index)
    }

    pub fn is_empty(&self) -> bool {
        self.live == 0
    }
}

impl<T> Default for Slots<T> {
    fn default() -> Self {
        Slots::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_freed_place_is_taken_next() {
        let mut slots = Slots::new();
        let a = slots.insert("a");
        let b = slots.insert("b");
        assert_eq!(slots.remove(a), Some("a"));
        assert_eq!(slots.get(a), None);
        let c = slots.insert("c");
        assert_eq!(c, a);
        assert_eq!(slots.len(), 2);
        assert_eq!(slots.get(b), Some(&"b"));
    }
}
