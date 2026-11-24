//! The hash map and set of the compiler: entries in a vector, in the
//! order they were inserted, and a table of their places.
//!
//! An answer that follows the order of a map follows the order of its
//! insertions, which the work that made them fixes, and never the hash of
//! a key: a key that holds an address hashes by where the allocator put
//! it, which changes from one run to the next, and so would any order the
//! table gave. This is the design of the `indexmap` crate (Bluss and
//! Cuviper), the map rustc keeps where an order must be stable.
//!
//! The table is open addressing with linear probing, at most half full,
//! each slot the place of an entry plus one, or zero where it is empty;
//! each entry keeps its hash, so growing reads no key. A removal moves
//! the last entry into the place of the one removed (`swap_remove`), so
//! the order after it is still fixed by the work, and frees the slot by
//! shifting back the run after it (Knuth, The Art of Computer
//! Programming, vol. 3, 6.4, Algorithm R).
//!
//! Time: O(1) expected for a lookup, an insertion and a removal; O(n) to
//! iterate. Space: the entries, and two to four words of table for each.

use std::borrow::Borrow;
use std::fmt;
use std::hash::{Hash, Hasher};

use crate::WordHasher;

/// An entry of a map: its hash, its key and its value.
pub struct Bucket<K, V> {
    hash: u64,
    key: K,
    value: V,
}

impl<K: Clone, V: Clone> Clone for Bucket<K, V> {
    fn clone(&self) -> Self {
        Self {
            hash: self.hash,
            key: self.key.clone(),
            value: self.value.clone(),
        }
    }
}

/// A hash map whose order is the order of its insertions.
pub struct Map<K, V> {
    entries: Vec<Bucket<K, V>>,
    /// A power of two of slots, or none.
    slots: Vec<u32>,
    /// Made by the engine: iterated in the order of insertion whatever
    /// the census draws (`census.rs`).
    natural: bool,
}

fn hash_of<Q: Hash + ?Sized>(key: &Q) -> u64 {
    let mut hasher = WordHasher::default();
    key.hash(&mut hasher);
    hasher.finish()
}

impl<K, V> Map<K, V> {
    #[must_use]
    #[track_caller]
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
            slots: Vec::new(),
            natural: crate::census::engine_place(std::panic::Location::caller()),
        }
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn clear(&mut self) {
        self.entries.clear();
        self.slots.iter_mut().for_each(|slot| *slot = 0);
    }

    pub fn iter(&self) -> Iter<'_, K, V> {
        Iter {
            entries: &self.entries,
            order: crate::census::map_order(self.entries.len(), self.natural)
                .map(std::sync::Arc::from),
            front: 0,
            back: self.entries.len(),
        }
    }

    /// The census (`LUMINUS_MAP_ORDER`): the entries laid in the order
    /// it draws, the table built again, before a walk that changes them.
    fn shuffled(&mut self) {
        let Some(order) = crate::census::map_order(self.entries.len(), self.natural) else {
            return;
        };
        let mut taken: Vec<Option<Bucket<K, V>>> = self.entries.drain(..).map(Some).collect();
        self.entries = order
            .iter()
            .map(|&place| taken[place as usize].take().expect("a place once"))
            .collect();
        self.rebuild();
    }

    fn rebuild(&mut self) {
        let size = self.slots.len();
        if size == 0 {
            return;
        }
        self.slots = vec![0; size];
        let mask = size - 1;
        for (index, bucket) in self.entries.iter().enumerate() {
            let mut slot = bucket.hash as usize & mask;
            while self.slots[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            self.slots[slot] = index as u32 + 1;
        }
    }

    pub fn iter_mut(
        &mut self,
    ) -> impl DoubleEndedIterator<Item = (&K, &mut V)> + ExactSizeIterator {
        self.shuffled();
        self.entries
            .iter_mut()
            .map(|bucket| (&bucket.key, &mut bucket.value))
    }

    pub fn keys(&self) -> impl DoubleEndedIterator<Item = &K> + ExactSizeIterator + Clone {
        self.iter().map(|(key, _)| key)
    }

    pub fn values(&self) -> impl DoubleEndedIterator<Item = &V> + ExactSizeIterator + Clone {
        self.iter().map(|(_, value)| value)
    }

    pub fn values_mut(&mut self) -> impl DoubleEndedIterator<Item = &mut V> + ExactSizeIterator {
        self.shuffled();
        self.entries.iter_mut().map(|bucket| &mut bucket.value)
    }

    pub fn into_values(mut self) -> impl DoubleEndedIterator<Item = V> + ExactSizeIterator {
        self.shuffled();
        self.entries.into_iter().map(|bucket| bucket.value)
    }

    pub fn into_keys(mut self) -> impl DoubleEndedIterator<Item = K> + ExactSizeIterator {
        self.shuffled();
        self.entries.into_iter().map(|bucket| bucket.key)
    }

    /// Takes every entry, in order.
    pub fn drain(&mut self) -> impl DoubleEndedIterator<Item = (K, V)> + ExactSizeIterator + '_ {
        self.shuffled();
        self.slots.iter_mut().for_each(|slot| *slot = 0);
        self.entries
            .drain(..)
            .map(|bucket| (bucket.key, bucket.value))
    }

    fn mask(&self) -> usize {
        self.slots.len() - 1
    }

    /// The slot that holds the place `index`, found from its hash.
    fn slot_of(&self, hash: u64, index: usize) -> usize {
        let mask = self.mask();
        let mut slot = hash as usize & mask;
        loop {
            if self.slots[slot] as usize == index + 1 {
                return slot;
            }
            slot = (slot + 1) & mask;
        }
    }

    /// Makes room for one more entry, the table at most half full.
    fn grow(&mut self) {
        if (self.entries.len() + 1) * 2 <= self.slots.len() {
            return;
        }
        let size = (self.slots.len() * 2).max(8);
        self.slots = vec![0; size];
        let mask = size - 1;
        for (index, bucket) in self.entries.iter().enumerate() {
            let mut slot = bucket.hash as usize & mask;
            while self.slots[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            self.slots[slot] = index as u32 + 1;
        }
    }

    /// Empties a slot, shifting back the entries of the run after it that
    /// may stand there.
    fn free(&mut self, mut hole: usize) {
        let mask = self.mask();
        self.slots[hole] = 0;
        let mut slot = hole;
        loop {
            slot = (slot + 1) & mask;
            let held = self.slots[slot];
            if held == 0 {
                return;
            }
            let home = self.entries[held as usize - 1].hash as usize & mask;
            // The entry may move to the hole unless its home lies
            // cyclically after the hole and at or before its slot.
            let stays = if hole <= slot {
                hole < home && home <= slot
            } else {
                hole < home || home <= slot
            };
            if !stays {
                self.slots[hole] = held;
                self.slots[slot] = 0;
                hole = slot;
            }
        }
    }

    /// Removes the entry at a place, moving the last one into it.
    fn remove_at(&mut self, slot: usize, index: usize) -> (K, V) {
        self.free(slot);
        let last = self.entries.len() - 1;
        if index != last {
            let moved = self.slot_of(self.entries[last].hash, last);
            self.slots[moved] = index as u32 + 1;
        }
        let bucket = self.entries.swap_remove(index);
        (bucket.key, bucket.value)
    }

    /// Keeps the entries `keep` says, in their order.
    pub fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        self.shuffled();
        let before = self.entries.len();
        self.entries
            .retain_mut(|bucket| keep(&bucket.key, &mut bucket.value));
        if self.entries.len() != before {
            let size = self.slots.len();
            self.slots.clear();
            if size > 0 {
                self.slots = vec![0; size];
                let mask = size - 1;
                for (index, bucket) in self.entries.iter().enumerate() {
                    let mut slot = bucket.hash as usize & mask;
                    while self.slots[slot] != 0 {
                        slot = (slot + 1) & mask;
                    }
                    self.slots[slot] = index as u32 + 1;
                }
            }
        }
    }
}

impl<K: Hash + Eq, V> Map<K, V> {
    #[must_use]
    #[track_caller]
    pub fn with_capacity(capacity: usize) -> Self {
        let mut map = Self {
            entries: Vec::with_capacity(capacity),
            slots: Vec::new(),
            natural: crate::census::engine_place(std::panic::Location::caller()),
        };
        if capacity > 0 {
            map.slots = vec![0; (capacity * 2).next_power_of_two().max(8)];
        }
        map
    }

    /// The slot and the place of a key.
    fn find<Q>(&self, hash: u64, key: &Q) -> Option<(usize, usize)>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.mask();
        let mut slot = hash as usize & mask;
        loop {
            let held = self.slots[slot];
            if held == 0 {
                return None;
            }
            let bucket = &self.entries[held as usize - 1];
            if bucket.hash == hash && bucket.key.borrow() == key {
                return Some((slot, held as usize - 1));
            }
            slot = (slot + 1) & mask;
        }
    }

    pub fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        let (_, index) = self.find(hash_of(key), key)?;
        Some(&self.entries[index].value)
    }

    pub fn get_key_value<Q>(&self, key: &Q) -> Option<(&K, &V)>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        let (_, index) = self.find(hash_of(key), key)?;
        let bucket = &self.entries[index];
        Some((&bucket.key, &bucket.value))
    }

    pub fn get_mut<Q>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        let (_, index) = self.find(hash_of(key), key)?;
        Some(&mut self.entries[index].value)
    }

    pub fn contains_key<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.find(hash_of(key), key).is_some()
    }

    /// Puts a value at a key: one held before is given back and keeps its
    /// place; a new key goes last.
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        let hash = hash_of(&key);
        if let Some((_, index)) = self.find(hash, &key) {
            return Some(std::mem::replace(&mut self.entries[index].value, value));
        }
        self.push(hash, key, value);
        None
    }

    fn push(&mut self, hash: u64, key: K, value: V) -> usize {
        self.grow();
        let index = self.entries.len();
        self.entries.push(Bucket { hash, key, value });
        let mask = self.mask();
        let mut slot = hash as usize & mask;
        while self.slots[slot] != 0 {
            slot = (slot + 1) & mask;
        }
        self.slots[slot] = index as u32 + 1;
        index
    }

    /// Removes a key; the last entry takes its place in the order.
    pub fn remove<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.remove_entry(key).map(|(_, value)| value)
    }

    pub fn remove_entry<Q>(&mut self, key: &Q) -> Option<(K, V)>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        let (slot, index) = self.find(hash_of(key), key)?;
        Some(self.remove_at(slot, index))
    }

    pub fn entry(&mut self, key: K) -> Entry<'_, K, V> {
        let hash = hash_of(&key);
        match self.find(hash, &key) {
            Some((_, index)) => Entry::Occupied(OccupiedEntry { map: self, index }),
            None => Entry::Vacant(VacantEntry {
                map: self,
                hash,
                key,
            }),
        }
    }

    pub fn reserve(&mut self, additional: usize) {
        self.entries.reserve(additional);
    }
}

/// The entries of a map, in order: the order of insertion, or the
/// census's (`LUMINUS_MAP_ORDER`).
pub struct Iter<'a, K, V> {
    entries: &'a [Bucket<K, V>],
    order: Option<std::sync::Arc<[u32]>>,
    front: usize,
    back: usize,
}

impl<K, V> Clone for Iter<'_, K, V> {
    fn clone(&self) -> Self {
        Iter {
            entries: self.entries,
            order: self.order.clone(),
            front: self.front,
            back: self.back,
        }
    }
}

impl<'a, K, V> Iter<'a, K, V> {
    fn at(&self, place: usize) -> (&'a K, &'a V) {
        let place = self
            .order
            .as_ref()
            .map_or(place, |order| order[place] as usize);
        let bucket = &self.entries[place];
        (&bucket.key, &bucket.value)
    }
}

impl<'a, K, V> Iterator for Iter<'a, K, V> {
    type Item = (&'a K, &'a V);
    fn next(&mut self) -> Option<Self::Item> {
        if self.front == self.back {
            return None;
        }
        self.front += 1;
        Some(self.at(self.front - 1))
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.back - self.front, Some(self.back - self.front))
    }
}

impl<K, V> DoubleEndedIterator for Iter<'_, K, V> {
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.front == self.back {
            return None;
        }
        self.back -= 1;
        Some(self.at(self.back))
    }
}

impl<K, V> ExactSizeIterator for Iter<'_, K, V> {}

/// A place of a map, filled or not.
pub enum Entry<'a, K, V> {
    Occupied(OccupiedEntry<'a, K, V>),
    Vacant(VacantEntry<'a, K, V>),
}

pub struct OccupiedEntry<'a, K, V> {
    map: &'a mut Map<K, V>,
    index: usize,
}

pub struct VacantEntry<'a, K, V> {
    map: &'a mut Map<K, V>,
    hash: u64,
    key: K,
}

impl<'a, K: Hash + Eq, V> Entry<'a, K, V> {
    pub fn or_insert(self, value: V) -> &'a mut V {
        match self {
            Self::Occupied(entry) => entry.into_mut(),
            Self::Vacant(entry) => entry.insert(value),
        }
    }

    pub fn or_insert_with(self, value: impl FnOnce() -> V) -> &'a mut V {
        match self {
            Self::Occupied(entry) => entry.into_mut(),
            Self::Vacant(entry) => entry.insert(value()),
        }
    }

    pub fn or_default(self) -> &'a mut V
    where
        V: Default,
    {
        self.or_insert_with(V::default)
    }

    #[must_use]
    pub fn and_modify(mut self, change: impl FnOnce(&mut V)) -> Self {
        if let Self::Occupied(entry) = &mut self {
            change(entry.get_mut());
        }
        self
    }

    pub fn key(&self) -> &K {
        match self {
            Self::Occupied(entry) => entry.key(),
            Self::Vacant(entry) => &entry.key,
        }
    }
}

impl<'a, K: Hash + Eq, V> OccupiedEntry<'a, K, V> {
    pub fn key(&self) -> &K {
        &self.map.entries[self.index].key
    }

    pub fn get(&self) -> &V {
        &self.map.entries[self.index].value
    }

    pub fn get_mut(&mut self) -> &mut V {
        &mut self.map.entries[self.index].value
    }

    pub fn into_mut(self) -> &'a mut V {
        &mut self.map.entries[self.index].value
    }

    pub fn insert(&mut self, value: V) -> V {
        std::mem::replace(self.get_mut(), value)
    }

    pub fn remove(self) -> V {
        let hash = self.map.entries[self.index].hash;
        let slot = self.map.slot_of(hash, self.index);
        self.map.remove_at(slot, self.index).1
    }
}

impl<'a, K: Hash + Eq, V> VacantEntry<'a, K, V> {
    pub fn key(&self) -> &K {
        &self.key
    }

    pub fn insert(self, value: V) -> &'a mut V {
        let index = self.map.push(self.hash, self.key, value);
        &mut self.map.entries[index].value
    }
}

impl<K, V> Default for Map<K, V> {
    #[track_caller]
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Clone, V: Clone> Clone for Map<K, V> {
    fn clone(&self) -> Self {
        Self {
            entries: self.entries.clone(),
            slots: self.slots.clone(),
            natural: self.natural,
        }
    }
}

impl<K: fmt::Debug, V: fmt::Debug> fmt::Debug for Map<K, V> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_map().entries(self.iter()).finish()
    }
}

/// Two maps are equal where they hold the same entries, in any order.
impl<K: Hash + Eq, V: PartialEq> PartialEq for Map<K, V> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len()
            && self
                .iter()
                .all(|(key, value)| other.get(key) == Some(value))
    }
}

impl<K: Hash + Eq, V: Eq> Eq for Map<K, V> {}

impl<K: Hash + Eq, V, Q> std::ops::Index<&Q> for Map<K, V>
where
    K: Borrow<Q>,
    Q: Hash + Eq + ?Sized,
{
    type Output = V;

    fn index(&self, key: &Q) -> &V {
        self.get(key).expect("the key is in the map")
    }
}

impl<K: Hash + Eq, V> FromIterator<(K, V)> for Map<K, V> {
    #[track_caller]
    fn from_iter<I: IntoIterator<Item = (K, V)>>(entries: I) -> Self {
        let mut map = Self::new();
        map.extend(entries);
        map
    }
}

impl<K: Hash + Eq, V> Extend<(K, V)> for Map<K, V> {
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, entries: I) {
        for (key, value) in entries {
            self.insert(key, value);
        }
    }
}

impl<'a, K: Hash + Eq + Copy, V: Copy> Extend<(&'a K, &'a V)> for Map<K, V> {
    fn extend<I: IntoIterator<Item = (&'a K, &'a V)>>(&mut self, entries: I) {
        for (key, value) in entries {
            self.insert(*key, *value);
        }
    }
}

impl<K, V> IntoIterator for Map<K, V> {
    type Item = (K, V);
    type IntoIter = std::iter::Map<std::vec::IntoIter<Bucket<K, V>>, fn(Bucket<K, V>) -> (K, V)>;

    fn into_iter(mut self) -> Self::IntoIter {
        self.shuffled();
        let entries = std::mem::take(&mut self.entries);
        entries.into_iter().map(|bucket| (bucket.key, bucket.value))
    }
}

impl<'a, K, V> IntoIterator for &'a Map<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = Iter<'a, K, V>;

    fn into_iter(self) -> Iter<'a, K, V> {
        self.iter()
    }
}

impl<'a, K, V> IntoIterator for &'a mut Map<K, V> {
    type Item = (&'a K, &'a mut V);
    type IntoIter = std::iter::Map<
        std::slice::IterMut<'a, Bucket<K, V>>,
        fn(&'a mut Bucket<K, V>) -> (&'a K, &'a mut V),
    >;

    fn into_iter(self) -> Self::IntoIter {
        self.shuffled();
        self.entries
            .iter_mut()
            .map(|bucket| (&bucket.key, &mut bucket.value))
    }
}

/// A hash set whose order is the order of its insertions (`Map`).
pub struct Set<K> {
    map: Map<K, ()>,
}

impl<K> Set<K> {
    #[must_use]
    #[track_caller]
    pub fn new() -> Self {
        Self { map: Map::new() }
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.map.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }

    pub fn clear(&mut self) {
        self.map.clear();
    }

    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &K> + ExactSizeIterator + Clone {
        self.map.keys()
    }

    pub fn drain(&mut self) -> impl DoubleEndedIterator<Item = K> + ExactSizeIterator + '_ {
        self.map.drain().map(|(key, ())| key)
    }

    pub fn retain(&mut self, mut keep: impl FnMut(&K) -> bool) {
        self.map.retain(|key, ()| keep(key));
    }
}

impl<K: Hash + Eq> Set<K> {
    #[must_use]
    #[track_caller]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            map: Map::with_capacity(capacity),
        }
    }

    /// Whether the key is new.
    pub fn insert(&mut self, key: K) -> bool {
        self.map.insert(key, ()).is_none()
    }

    pub fn contains<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.map.contains_key(key)
    }

    pub fn get<Q>(&self, key: &Q) -> Option<&K>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.map.get_key_value(key).map(|(key, ())| key)
    }

    /// Whether the key was there.
    pub fn remove<Q>(&mut self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.map.remove(key).is_some()
    }

    /// The keys of this set not in the other, in this one's order.
    pub fn difference<'a>(&'a self, other: &'a Self) -> impl Iterator<Item = &'a K> + 'a {
        self.iter().filter(move |key| !other.contains(*key))
    }

    /// The keys of this set and then those of the other not in it.
    pub fn union<'a>(&'a self, other: &'a Self) -> impl Iterator<Item = &'a K> + 'a {
        self.iter().chain(other.difference(self))
    }

    pub fn intersection<'a>(&'a self, other: &'a Self) -> impl Iterator<Item = &'a K> + 'a {
        self.iter().filter(move |key| other.contains(*key))
    }

    #[must_use]
    pub fn is_subset(&self, other: &Self) -> bool {
        self.iter().all(|key| other.contains(key))
    }

    pub fn reserve(&mut self, additional: usize) {
        self.map.reserve(additional);
    }
}

impl<K> Default for Set<K> {
    #[track_caller]
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Clone> Clone for Set<K> {
    fn clone(&self) -> Self {
        Self {
            map: self.map.clone(),
        }
    }
}

impl<K: fmt::Debug> fmt::Debug for Set<K> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_set().entries(self.iter()).finish()
    }
}

impl<K: Hash + Eq> PartialEq for Set<K> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().all(|key| other.contains(key))
    }
}

impl<K: Hash + Eq> Eq for Set<K> {}

impl<K: Hash + Eq> FromIterator<K> for Set<K> {
    #[track_caller]
    fn from_iter<I: IntoIterator<Item = K>>(keys: I) -> Self {
        let mut set = Self::new();
        set.extend(keys);
        set
    }
}

impl<K: Hash + Eq> Extend<K> for Set<K> {
    fn extend<I: IntoIterator<Item = K>>(&mut self, keys: I) {
        for key in keys {
            self.insert(key);
        }
    }
}

impl<'a, K: Hash + Eq + Copy + 'a> Extend<&'a K> for Set<K> {
    fn extend<I: IntoIterator<Item = &'a K>>(&mut self, keys: I) {
        for key in keys {
            self.insert(*key);
        }
    }
}

impl<K> IntoIterator for Set<K> {
    type Item = K;
    type IntoIter = std::iter::Map<
        std::iter::Map<std::vec::IntoIter<Bucket<K, ()>>, fn(Bucket<K, ()>) -> (K, ())>,
        fn((K, ())) -> K,
    >;

    fn into_iter(self) -> Self::IntoIter {
        self.map.into_iter().map(|(key, ())| key)
    }
}

impl<'a, K> IntoIterator for &'a Set<K> {
    type Item = &'a K;
    type IntoIter = std::iter::Map<Iter<'a, K, ()>, fn((&'a K, &'a ())) -> &'a K>;

    fn into_iter(self) -> Self::IntoIter {
        self.map.iter().map(|(key, ())| key)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Inserts, removes and looks up against the standard map, over keys
    /// that collide in the table, and keeps the order of insertion.
    #[test]
    fn agrees_with_the_standard_map_and_keeps_its_order() {
        #[allow(clippy::disallowed_types)]
        let mut standard = Map::default();
        let mut map = Map::new();
        let mut order: Vec<u32> = Vec::new();
        let mut state = 12_345_u64;
        for _ in 0..20_000 {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1);
            let key = (state >> 33) as u32 % 600;
            let value = (state >> 13) as u32;
            match state >> 62 {
                0 => {
                    assert_eq!(map.remove(&key), standard.remove(&key));
                    if let Some(at) = order.iter().position(|&held| held == key) {
                        let last = order.len() - 1;
                        order.swap(at, last);
                        order.pop();
                    }
                }
                _ => {
                    if map.insert(key, value).is_none() {
                        order.push(key);
                    }
                    standard.insert(key, value);
                }
            }
            assert_eq!(map.len(), standard.len());
        }
        for key in 0..600 {
            assert_eq!(map.get(&key), standard.get(&key));
        }
        assert_eq!(map.keys().copied().collect::<Vec<_>>(), order);
    }
}
