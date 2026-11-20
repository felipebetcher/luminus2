//! What a loop whose body awaits goes over. The loop keeps its iterator
//! across each yield of the body, and a rule is `Copy` (`verbs.rs`), so
//! the iterator is `Copy` too, which none of the standard library is. A
//! loop over values goes over their indices and reads each.
//!
//! Time: O(1) a step.

use std::ops::{Add, Range};

/// The indices of a range, in order.
#[derive(Clone, Copy, Debug)]
pub struct Indices<T> {
    next: T,
    end: T,
}

/// The indices of `range`, as a loop that awaits goes over them.
pub fn indices<T>(range: Range<T>) -> Indices<T> {
    Indices {
        next: range.start,
        end: range.end,
    }
}

impl<T: Copy + PartialOrd + Add<Output = T> + From<u8>> Iterator for Indices<T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        if self.next >= self.end {
            return None;
        }
        let index = self.next;
        self.next = index + T::from(1);
        Some(index)
    }
}
