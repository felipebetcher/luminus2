//! What a loop whose body awaits goes over. The loop keeps its iterator
//! across each yield of the body, and a rule and a frame are `Copy`
//! (`verbs.rs`, `runs.rs`), so the iterator is `Copy` too, which none of
//! the standard library is. A loop over values goes over their indices
//! and reads each.
//!
//! In a `#[waits]` function, the macro makes each loop whose body awaits
//! walk `loop_over` of what it was written over: a range walks its
//! `indices`, a slice a `Slice`, an array of `Copy` items its `Array`,
//! which holds them, and a list its `Items`. A walk is handed the run at
//! each step (`Walk`), so it keeps no copy of it across the wait.
//!
//! Time: O(1) a step.

use std::ops::{Add, Range};

use crate::Run;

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

/// The items of a slice, in order, by a `Copy` iterator.
#[derive(Debug)]
pub struct Slice<'a, T> {
    items: &'a [T],
    next: usize,
}

impl<T> Clone for Slice<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Slice<'_, T> {}

impl<'a, T> Iterator for Slice<'a, T> {
    type Item = &'a T;

    fn next(&mut self) -> Option<&'a T> {
        let item = self.items.get(self.next)?;
        self.next += 1;
        Some(item)
    }
}

/// The items of an array of `Copy` items, in order, by a `Copy` iterator
/// that holds them.
#[derive(Clone, Copy, Debug)]
pub struct Array<T, const N: usize> {
    items: [T; N],
    next: usize,
}

impl<T: Copy, const N: usize> Iterator for Array<T, N> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        let item = *self.items.get(self.next)?;
        self.next += 1;
        Some(item)
    }
}

/// What a loop whose body waits walks: its items, one a step. Each step
/// is handed the run, which the loop keeps no copy of across the wait.
pub trait Walk {
    type Item;

    /// The next item, in the run `run` runs.
    fn next(&mut self, run: Run<'_, '_>) -> Option<Self::Item>;
}

impl<T: Copy + PartialOrd + Add<Output = T> + From<u8>> Walk for Indices<T> {
    type Item = T;

    fn next(&mut self, _: Run<'_, '_>) -> Option<T> {
        Iterator::next(self)
    }
}

impl<'a, T> Walk for Slice<'a, T> {
    type Item = &'a T;

    fn next(&mut self, _: Run<'_, '_>) -> Option<&'a T> {
        Iterator::next(self)
    }
}

impl<T: Copy, const N: usize> Walk for Array<T, N> {
    type Item = T;

    fn next(&mut self, _: Run<'_, '_>) -> Option<T> {
        Iterator::next(self)
    }
}

/// What a loop whose body waits may go over: what gives a `Copy` walk.
#[diagnostic::on_unimplemented(
    message = "a loop whose body waits goes over a range, a slice, an array or `indices`: `{Self}` is none of them",
    label = "the loop keeps its iterator across the wait, so the iterator is `Copy`",
    note = "go over the indices of the items, or over a slice of them"
)]
pub trait LoopOver {
    type Walk: Walk + Copy;

    /// The walk over its items.
    fn loop_over(self) -> Self::Walk;
}

impl<T: Copy + PartialOrd + Add<Output = T> + From<u8>> LoopOver for Range<T> {
    type Walk = Indices<T>;

    fn loop_over(self) -> Indices<T> {
        indices(self)
    }
}

impl<T: Copy + PartialOrd + Add<Output = T> + From<u8>> LoopOver for Indices<T> {
    type Walk = Indices<T>;

    fn loop_over(self) -> Indices<T> {
        self
    }
}

impl<'a, T> LoopOver for &'a [T] {
    type Walk = Slice<'a, T>;

    fn loop_over(self) -> Slice<'a, T> {
        Slice {
            items: self,
            next: 0,
        }
    }
}

impl<'a, T, const N: usize> LoopOver for &'a [T; N] {
    type Walk = Slice<'a, T>;

    fn loop_over(self) -> Slice<'a, T> {
        Slice {
            items: self,
            next: 0,
        }
    }
}

impl<T: Copy, const N: usize> LoopOver for [T; N] {
    type Walk = Array<T, N>;

    fn loop_over(self) -> Array<T, N> {
        Array {
            items: self,
            next: 0,
        }
    }
}

/// What a loop whose body waits goes over in a `#[waits]` function.
#[doc(hidden)]
pub fn loop_over<T: LoopOver>(over: T) -> T::Walk {
    over.loop_over()
}
