//! What the engine reads ahead of where it stopped is taken back
//! (`Ahead` in `replay.rs`): each structure of its state keeps, while it
//! reads ahead, what each change replaced, and gives it back in the
//! reverse order. This is the trail of a Prolog machine, on which a
//! choice point comes back to a binding (Warren, "An abstract Prolog
//! instruction set", 1983), and of a SAT solver's assignment: what is
//! undone is what was done, and nothing is copied ahead of a change.
//!
//! Where the engine reads for the count, nothing is kept, and a change
//! costs what it costs on a vector or a map.
//!
//! Time: O(1) for each change kept, beside the values a cut removes,
//! and the same to give it back. Space: what each change replaced,
//! while the engine reads ahead.

use std::hash::Hash;
use std::ops::Deref;

use luminus_structures::Map;

/// A vector whose changes are kept while its engine reads ahead.
pub(super) struct Trailed<T> {
    items: Vec<T>,
    kept: Vec<Change<T>>,
    keeping: bool,
}

/// What a change of a vector replaced.
enum Change<T> {
    Pushed,
    Popped(T),
    Set(usize, T),
    /// The items from that length on were cut.
    Cut(usize, Vec<T>),
    /// Items were added from that length on.
    Extended(usize),
}

impl<T> Deref for Trailed<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.items
    }
}

impl<T: Clone> Trailed<T> {
    pub(super) fn new() -> Self {
        Self {
            items: Vec::new(),
            kept: Vec::new(),
            keeping: false,
        }
    }

    pub(super) fn push(&mut self, item: T) {
        self.items.push(item);
        if self.keeping {
            self.kept.push(Change::Pushed);
        }
    }

    pub(super) fn pop(&mut self) -> Option<T> {
        let item = self.items.pop()?;
        if self.keeping {
            self.kept.push(Change::Popped(item.clone()));
        }
        Some(item)
    }

    /// Replaces the item at `index`.
    pub(super) fn set(&mut self, index: usize, item: T) {
        let was = std::mem::replace(&mut self.items[index], item);
        if self.keeping {
            self.kept.push(Change::Set(index, was));
        }
    }

    /// Changes the last item, where there is one.
    pub(super) fn update_last(&mut self, change: impl FnOnce(&mut T)) -> bool {
        let Some(last) = self.items.len().checked_sub(1) else {
            return false;
        };
        let mut item = self.items[last].clone();
        change(&mut item);
        self.set(last, item);
        true
    }

    /// Cuts the items from `at` on, and answers them.
    pub(super) fn split_off(&mut self, at: usize) -> Vec<T> {
        let cut = self.items.split_off(at);
        if self.keeping {
            self.kept.push(Change::Cut(at, cut.clone()));
        }
        cut
    }

    /// Removes the item at `index`, and the items after it come one
    /// nearer.
    pub(super) fn remove(&mut self, index: usize) -> T {
        let tail = self.split_off(index);
        let mut tail = tail.into_iter();
        let removed = tail.next();
        self.extend(tail);
        removed.unwrap_or_else(|| unreachable!("an index inside the vector"))
    }

    pub(super) fn extend(&mut self, items: impl IntoIterator<Item = T>) {
        let length = self.items.len();
        self.items.extend(items);
        if self.keeping && self.items.len() > length {
            self.kept.push(Change::Extended(length));
        }
    }

    /// The same items, with no change kept.
    pub(super) fn copied(&self) -> Self {
        Self {
            items: self.items.clone(),
            kept: Vec::new(),
            keeping: false,
        }
    }

    /// The changes kept so far: where `back` comes back to.
    pub(super) fn mark(&self) -> usize {
        self.kept.len()
    }

    /// Gives back what each change since `mark` replaced, the last first.
    pub(super) fn back(&mut self, mark: usize) {
        while self.kept.len() > mark {
            match self.kept.pop() {
                Some(Change::Pushed) => {
                    self.items.pop();
                }
                Some(Change::Popped(item)) => self.items.push(item),
                Some(Change::Set(index, item)) => self.items[index] = item,
                Some(Change::Cut(at, cut)) => {
                    self.items.truncate(at);
                    self.items.extend(cut);
                }
                Some(Change::Extended(length)) => self.items.truncate(length),
                None => {}
            }
        }
    }

    /// Keeps each change from here on, or, at the end of a reading ahead
    /// whose changes were all given back, no more.
    pub(super) fn keep(&mut self, keeping: bool) {
        debug_assert!(self.kept.is_empty(), "a trail starts and ends empty");
        self.keeping = keeping;
    }
}

/// A map whose changes are kept while its engine reads ahead.
pub(super) struct TrailedMap<K, V> {
    entries: Map<K, V>,
    kept: Vec<(K, Option<V>)>,
    keeping: bool,
}

impl<K: Copy + Eq + Hash, V: Clone> TrailedMap<K, V> {
    pub(super) fn new() -> Self {
        Self {
            entries: Map::default(),
            kept: Vec::new(),
            keeping: false,
        }
    }

    pub(super) fn get(&self, key: &K) -> Option<&V> {
        self.entries.get(key)
    }

    pub(super) fn contains_key(&self, key: &K) -> bool {
        self.entries.contains_key(key)
    }

    pub(super) fn insert(&mut self, key: K, value: V) {
        let was = self.entries.insert(key, value);
        if self.keeping {
            self.kept.push((key, was));
        }
    }

    pub(super) fn mark(&self) -> usize {
        self.kept.len()
    }

    pub(super) fn back(&mut self, mark: usize) {
        while self.kept.len() > mark {
            let Some((key, was)) = self.kept.pop() else {
                break;
            };
            match was {
                Some(value) => {
                    self.entries.insert(key, value);
                }
                None => {
                    self.entries.remove(&key);
                }
            }
        }
    }

    pub(super) fn keep(&mut self, keeping: bool) {
        debug_assert!(self.kept.is_empty(), "a trail starts and ends empty");
        self.keeping = keeping;
    }
}
