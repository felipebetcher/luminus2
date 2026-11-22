//! A queue of work: first in, first out, or taken out of turn.
//!
//! Time: O(1) amortized to push and to pop. Space: what is queued.

use std::collections::VecDeque;

pub struct Queue<T>(VecDeque<T>);

impl<T> Queue<T> {
    pub fn new() -> Self {
        Queue(VecDeque::new())
    }

    pub fn push(&mut self, value: T) {
        self.0.push_back(value);
    }

    pub fn pop(&mut self) -> Option<T> {
        self.0.pop_front()
    }

    /// The value at `index` from the front, taken out of turn: the last
    /// takes its place.
    pub fn take(&mut self, index: usize) -> Option<T> {
        self.0.swap_remove_back(index)
    }

    /// What is queued, from the front.
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        self.0.iter()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl<T> Default for Queue<T> {
    fn default() -> Self {
        Queue::new()
    }
}
