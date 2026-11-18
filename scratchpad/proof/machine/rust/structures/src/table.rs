//! A table of values of one type, known by typed handles.
//!
//! Values are kept in blocks of a fixed size that are never grown, so a
//! value stays where it was put while the table grows: no growth copies
//! what is already there. `Slots` also takes values out, and gives their
//! places to the next values put in.
//!
//! Time: O(1) for each operation. Space: the values, and one block not
//! yet full.

use std::fmt;
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;

const BLOCK: usize = 256;

/// A handle of a `T` in a table.
pub struct Id<T> {
    index: u32,
    of: PhantomData<fn() -> T>,
}

impl<T> Id<T> {
    pub fn new(index: usize) -> Self {
        Id {
            index: u32::try_from(index).expect("a table holds fewer than 2^32 values"),
            of: PhantomData,
        }
    }

    pub fn index(self) -> usize {
        self.index as usize
    }
}

impl<T> Clone for Id<T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for Id<T> {}
impl<T> PartialEq for Id<T> {
    fn eq(&self, other: &Self) -> bool {
        self.index == other.index
    }
}
impl<T> Eq for Id<T> {}
impl<T> PartialOrd for Id<T> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl<T> Ord for Id<T> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.index.cmp(&other.index)
    }
}
impl<T> Hash for Id<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.index.hash(state);
    }
}
impl<T> fmt::Debug for Id<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
        write!(formatter, "#{}", self.index)
    }
}

/// Values in blocks that never move.
pub struct Table<T> {
    blocks: Vec<Vec<T>>,
    length: usize,
}

impl<T> Table<T> {
    pub fn new() -> Self {
        Table {
            blocks: Vec::new(),
            length: 0,
        }
    }

    pub fn push(&mut self, value: T) -> Id<T> {
        if self.length.is_multiple_of(BLOCK) {
            self.blocks.push(Vec::with_capacity(BLOCK));
        }
        let id = Id::new(self.length);
        self.blocks
            .last_mut()
            .expect("a block was made")
            .push(value);
        self.length += 1;
        id
    }

    pub fn get(&self, id: Id<T>) -> &T {
        &self.blocks[id.index() / BLOCK][id.index() % BLOCK]
    }

    pub fn get_mut(&mut self, id: Id<T>) -> &mut T {
        &mut self.blocks[id.index() / BLOCK][id.index() % BLOCK]
    }

    pub fn len(&self) -> usize {
        self.length
    }

    pub fn is_empty(&self) -> bool {
        self.length == 0
    }

    /// Every handle, in the order the values were put in.
    pub fn ids(&self) -> impl Iterator<Item = Id<T>> + use<T> {
        (0..self.length).map(Id::new)
    }
}

impl<T> Default for Table<T> {
    fn default() -> Self {
        Table::new()
    }
}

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
                *self.values.get_mut(Id::new(id.index())) = Some(value);
                id
            }
            None => Id::new(self.values.push(Some(value)).index()),
        }
    }

    pub fn remove(&mut self, id: Id<T>) -> Option<T> {
        let value = self.values.get_mut(Id::new(id.index())).take();
        if value.is_some() {
            self.free.push(id);
            self.live -= 1;
        }
        value
    }

    pub fn get(&self, id: Id<T>) -> Option<&T> {
        self.values.get(Id::new(id.index())).as_ref()
    }

    pub fn get_mut(&mut self, id: Id<T>) -> Option<&mut T> {
        self.values.get_mut(Id::new(id.index())).as_mut()
    }

    /// Puts `value` back at `id`, which must be free: a value taken out
    /// and given back keeps its handle.
    pub fn restore(&mut self, id: Id<T>, value: T) {
        let slot = self.values.get_mut(Id::new(id.index()));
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
        self.values
            .ids()
            .filter(|id| self.values.get(*id).is_some())
            .map(|id| Id::new(id.index()))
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
    fn a_value_stays_where_it_was_put() {
        let mut table = Table::new();
        let first = table.push(7);
        let address = table.get(first) as *const i32;
        for n in 0..10 * BLOCK as i32 {
            table.push(n);
        }
        assert_eq!(table.get(first) as *const i32, address);
        assert_eq!(*table.get(Id::new(BLOCK + 1)), BLOCK as i32);
    }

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
