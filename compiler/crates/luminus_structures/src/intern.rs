//! The table that makes equal things one id, for things held elsewhere.
//!
//! Open addressing with linear probing over slots of 8 bytes: an id and 32
//! bits of its hash. The caller holds the things, gives the hash, and says
//! whether a candidate id is the thing sought, so a thing of any length is
//! stored once, by its owner. This is the map of Zig's `InternPool`
//! (`src/InternPool.zig`, `Shard`).
//!
//! A lookup and an insertion are O(1) expected. The table is at most 3/5
//! full and doubles, so it holds between 13 and 27 bytes for each id.

use crate::Id;

pub struct InternTable<T> {
    /// Zero for an empty slot; otherwise the word of an id in the low half
    /// and the high half of its hash in the high half.
    slots: Vec<u64>,
    count: usize,
    of: std::marker::PhantomData<fn() -> T>,
}

impl<T> InternTable<T> {
    #[must_use]
    pub fn new() -> Self {
        Self {
            slots: Vec::new(),
            count: 0,
            of: std::marker::PhantomData,
        }
    }

    /// The id inserted under `hash` that `same` accepts.
    pub fn find(&self, hash: u64, mut same: impl FnMut(Id<T>) -> bool) -> Option<Id<T>> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let fragment = hash >> 32;
        let mut position = fragment as usize & mask;
        loop {
            let slot = self.slots[position];
            let id = Id::from_word(slot as u32)?;
            if slot >> 32 == fragment && same(id) {
                return Some(id);
            }
            position = (position + 1) & mask;
        }
    }

    /// Adds an id that `find` does not give under this hash.
    pub fn insert(&mut self, hash: u64, id: Id<T>) {
        if (self.count + 1) * 5 > self.slots.len() * 3 {
            self.grow();
        }
        Self::place(&mut self.slots, hash >> 32 << 32 | u64::from(id.word()));
        self.count += 1;
    }

    fn place(slots: &mut [u64], slot: u64) {
        let mask = slots.len() - 1;
        let mut position = (slot >> 32) as usize & mask;
        while slots[position] != 0 {
            position = (position + 1) & mask;
        }
        slots[position] = slot;
    }

    fn grow(&mut self) {
        let capacity = (self.slots.len() * 2).max(16);
        let mut slots = vec![0; capacity];
        for &slot in &self.slots {
            if slot != 0 {
                Self::place(&mut slots, slot);
            }
        }
        self.slots = slots;
    }
}

impl<T> Default for InternTable<T> {
    fn default() -> Self {
        Self::new()
    }
}
