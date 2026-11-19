//! What rules that run interleaved may share: what does not change, and
//! what only grows in a way no rule can watch.
//!
//! `Shareable` is an auto trait: a type is shareable where all it holds
//! is, and `UnsafeCell` is not, so neither is anything that changes behind
//! a shared reference (`Cell`, `RefCell`, `Mutex`, the atomics). A rule
//! is given its language's shared state by `&`, and the machine asks that
//! it be `Shareable`: so two rules can share no state one changes and the
//! other reads, which would make an answer follow the order of their
//! steps, escape the memory's record of what an answer read, and outlive a
//! trial that failed.
//!
//! `Arena` is the one shared thing that changes: values are pushed, each
//! read back by the handle its push gave, and none is changed or taken out
//! while it is shared. A rule cannot tell how many others pushed: there is
//! no length and no walk until the arena is given back whole. So a push in
//! any order leaves every rule seeing what it saw.
//!
//! `Interned` is an arena that keeps each value once: a push of a value
//! equal to one pushed before gives that one's handle. Two rules that make
//! one value get one handle, in whatever order they ran; a handle is
//! compared for equality only, since its number follows the order of the
//! pushes.
//!
//! Time: O(1) to push and to read, expected O(1) to intern. Space: the
//! values, one block not yet full, and for `Interned` 13 to 27 bytes of
//! its table for each value.
//!
//! This module is the one place of the compiler with `unsafe`: each use
//! says why it holds.

#![allow(unsafe_code)]

use std::cell::UnsafeCell;
use std::sync::Arc;

use std::hash::{BuildHasher, Hash};

use crate::{Id, InternTable, WordBuildHasher};

/// What rules that run interleaved may share.
///
/// What changes behind a shared reference is not shareable:
///
/// ```compile_fail,E0277
/// fn shareable<T: luminus_structures::Shareable>() {}
/// shareable::<std::cell::RefCell<u32>>();
/// ```
///
/// ```compile_fail,E0277
/// fn shareable<T: luminus_structures::Shareable>() {}
/// shareable::<std::cell::Cell<u32>>();
/// ```
///
/// ```compile_fail,E0277
/// fn shareable<T: luminus_structures::Shareable>() {}
/// shareable::<std::sync::Mutex<u32>>();
/// ```
///
/// # Safety
///
/// A type that holds an `UnsafeCell` and implements it promises that what
/// a shared reference reaches never changes in a way a reader can see.
pub unsafe auto trait Shareable {}

impl<T: ?Sized> !Shareable for UnsafeCell<T> {}

// SAFETY: the count of an `Arc` changes, and nothing reads it but the
// `Arc` itself; what it shares is reached only by `&`.
unsafe impl<T: ?Sized + Shareable> Shareable for Arc<T> {}

const BLOCK: usize = 256;

/// Values pushed through a shared reference and read back by handle.
pub struct Arena<T> {
    /// Blocks of `BLOCK` values. A block is made with its whole capacity
    /// and never grows past it, so a value never moves once pushed.
    blocks: UnsafeCell<Vec<Vec<T>>>,
}

// SAFETY: a push adds a value no handle reached before, and a read reaches
// a value that no push moves or changes (`push`, `get`). No length is read
// while the arena is shared.
unsafe impl<T: Shareable> Shareable for Arena<T> {}

impl<T> Arena<T> {
    #[must_use]
    pub fn new() -> Self {
        Arena {
            blocks: UnsafeCell::new(Vec::new()),
        }
    }

    /// Puts `value` in, and gives the handle it is read back by.
    pub fn push(&self, value: T) -> Id<T> {
        // SAFETY: an `Arena` is not `Sync` (it holds an `UnsafeCell`), so
        // no other thread reaches it, and no reference into `blocks` itself
        // outlives a call of `push` or `get`: `get` hands out a reference
        // to a value inside a block, whose buffer this push neither moves
        // (a block never grows past its capacity) nor writes over. Moving
        // `value` in runs no code of the arena's.
        let blocks = unsafe { &mut *self.blocks.get() };
        if blocks.last().is_none_or(|block| block.len() == BLOCK) {
            blocks.push(Vec::with_capacity(BLOCK));
        }
        let index = (blocks.len() - 1) * BLOCK + blocks.last().map_or(0, Vec::len);
        blocks.last_mut().expect("a block was made").push(value);
        Id::from_index(index)
    }

    /// The value its push gave `id` for.
    #[must_use]
    pub fn get(&self, id: Id<T>) -> &T {
        // SAFETY: as in `push`: the value lives in a block's buffer, which
        // no later push moves or changes, as long as the arena is.
        let blocks = unsafe { &*self.blocks.get() };
        &blocks[id.index() / BLOCK][id.index() % BLOCK]
    }

    /// The values, once the arena is no longer shared, in the order pushed.
    #[must_use]
    pub fn into_values(self) -> Vec<T> {
        self.blocks.into_inner().into_iter().flatten().collect()
    }
}

impl<T> Default for Arena<T> {
    fn default() -> Self {
        Arena::new()
    }
}

/// Values pushed through a shared reference, each kept once, and read
/// back by handle.
pub struct Interned<T> {
    values: Arena<T>,
    /// The handle of each value, by its hash.
    handles: UnsafeCell<InternTable<T>>,
}

// SAFETY: as for `Arena`; the table of handles is reached only inside
// `intern`, which hands out no reference into it, and what it says of a
// value (its handle) is the same whoever asked first.
unsafe impl<T: Shareable> Shareable for Interned<T> {}

impl<T: Eq + Hash> Interned<T> {
    #[must_use]
    pub fn new() -> Self {
        Interned {
            values: Arena::new(),
            handles: UnsafeCell::new(InternTable::new()),
        }
    }

    /// The handle of `value`, made where none is.
    pub fn intern(&self, value: T) -> Id<T> {
        let hash = WordBuildHasher::default().hash_one(&value);
        // SAFETY: an `Interned` is not `Sync`, and no reference into the
        // table outlives this call. Comparing two values runs `T`'s `eq`,
        // which reads values and cannot reach this table.
        let handles = unsafe { &mut *self.handles.get() };
        if let Some(id) = handles.find(hash, |id| *self.values.get(id) == value) {
            return id;
        }
        let id = self.values.push(value);
        handles.insert(hash, id);
        id
    }

    /// The value `id` is the handle of.
    #[must_use]
    pub fn get(&self, id: Id<T>) -> &T {
        self.values.get(id)
    }
}

impl<T: Eq + Hash> Default for Interned<T> {
    fn default() -> Self {
        Interned::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_value_pushed_stays_where_it_was() {
        let arena = Arena::new();
        let first = arena.push(7);
        let address = arena.get(first) as *const i32;
        let mut later = Vec::new();
        for n in 0..10 * BLOCK as i32 {
            later.push(arena.push(n));
        }
        assert_eq!(arena.get(first) as *const i32, address);
        assert_eq!(*arena.get(later[BLOCK + 1]), BLOCK as i32 + 1);
        assert_eq!(arena.into_values().len(), 10 * BLOCK + 1);
    }

    fn shareable<T: Shareable + ?Sized>() {}

    #[test]
    fn frozen_values_and_arenas_are_shareable() {
        shareable::<Vec<String>>();
        shareable::<Arc<Box<u32>>>();
        shareable::<Arena<u32>>();
        shareable::<Interned<u32>>();
    }

    #[test]
    fn equal_values_are_one_handle() {
        let interned = Interned::new();
        let a = interned.intern((1, 2));
        let b = interned.intern((3, 4));
        for n in 0..10 * BLOCK as i32 {
            interned.intern((n, n));
        }
        assert_eq!(interned.intern((1, 2)), a);
        assert_ne!(a, b);
        assert_eq!(*interned.get(b), (3, 4));
    }
}
