//! A queue of work: first in, first out.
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
