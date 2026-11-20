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
//! `Filled` keeps a value for each key, filled once: the value of a pure
//! function of the key, which whoever fills it computes the same. A rule
//! that finds the key empty computes the value and fills it; one that
//! finds it filled reads what it would have computed. So what a rule
//! reads does not follow the order of the fills, nor whether a trial that
//! filled one failed. That each filler writes the same value is the
//! caller's promise, which a fill checks where assertions run.
//!
//! Time: O(1) to push and to read, expected O(1) to intern, to fill and
//! to look a key up. Space: the values, one block not yet full, for
//! `Interned` 13 to 27 bytes of its table for each value, and for
//! `Filled` each key and value with two to four words of table.
//!
//! `Arrays` (`arrays.rs`) is what a rule keeps for itself: arrays and
//! dictionaries that are never changed once made, each held by a `Copy`
//! handle that has no equality.
//!
//! This module and `arrays.rs` are the one place of the compiler with
//! `unsafe`: each use says why it holds.

#![allow(unsafe_code)]

mod arrays;

use std::cell::UnsafeCell;
use std::sync::Arc;

pub use arrays::{Array, Arrays, Dictionary};

use std::hash::{BuildHasher, Hash};

use crate::{Id, InternTable, Map, WordBuildHasher};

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

    /// Every value interned, once the interner is given back whole.
    #[must_use]
    pub fn into_values(self) -> Vec<T> {
        self.values.into_values()
    }
}

impl<T: Eq + Hash> Default for Interned<T> {
    fn default() -> Self {
        Interned::new()
    }
}

/// A value for each key, each filled once with what a pure function of
/// the key gives. A reader is never shown whether a key was filled: it
/// asks for the value and says how to compute it, and is given the value
/// kept or the one it computed. So what it reads is that pure function,
/// whoever filled the key and when.
pub struct Filled<K, V> {
    values: UnsafeCell<Map<K, V>>,
}

// SAFETY: a key reads as the one value the key determines, kept by
// whoever computed it first (`get_or_compute`). The map is reached only
// inside that function, which hands out no reference into it and holds
// none while the computation runs.
unsafe impl<K: Shareable, V: Shareable> Shareable for Filled<K, V> {}

impl<K: Eq + Hash, V: Copy + Eq + std::fmt::Debug> Filled<K, V> {
    #[must_use]
    pub fn new() -> Self {
        Filled {
            values: UnsafeCell::new(Map::default()),
        }
    }

    /// The value of `key`: the one kept, or what `compute` gives where
    /// none is, kept where it is one (`Ok`). What `compute` gives that is
    /// no value of the key (`Err`) is handed back and not kept. `compute`
    /// is given `context`, the one thing it may change, and changes
    /// nothing of the reader's own: a closure that set a flag of the
    /// reader's where it runs does not compile, so the reader cannot learn
    /// whether the key was kept.
    ///
    /// ```compile_fail,E0594
    /// let filled = luminus_structures::Filled::<u32, u32>::new();
    /// let mut kept = true;
    /// let _ = filled.get_or_compute(1, &mut (), |_| {
    ///     kept = false;
    ///     Ok::<_, ()>(2)
    /// });
    /// ```
    ///
    /// # Errors
    ///
    /// What `compute` gives that is not kept.
    pub fn get_or_compute<C, E>(
        &self,
        key: K,
        context: &mut C,
        compute: impl Fn(&mut C) -> Result<V, E>,
    ) -> Result<V, E> {
        // SAFETY: a `Filled` is not `Sync`, and no reference into the map
        // outlives the lookup. Hashing and comparing a key runs `K`'s
        // code, which reads keys and cannot reach this map.
        if let Some(value) = unsafe { &*self.values.get() }.get(&key) {
            return Ok(*value);
        }
        let value = compute(context)?;
        // SAFETY: as above; `compute`, which may read this map, has
        // returned, and no reference into it is out while it grows.
        let values = unsafe { &mut *self.values.get() };
        let before = values.insert(key, value);
        debug_assert!(
            before.is_none_or(|before| before == value),
            "a key filled with two values: {before:?} and {value:?}"
        );
        Ok(value)
    }
}

impl<K: Eq + Hash, V: Copy + Eq + std::fmt::Debug> Default for Filled<K, V> {
    fn default() -> Self {
        Filled::new()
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
        shareable::<Filled<u32, u32>>();
        shareable::<Arrays>();
    }

    #[test]
    fn a_key_reads_what_it_was_first_computed_as() {
        let filled = Filled::new();
        assert_eq!(filled.get_or_compute(3, &mut (), |_| Ok::<_, ()>(9)), Ok(9));
        assert_eq!(filled.get_or_compute(3, &mut (), |_| Err(())), Ok(9));
        assert_eq!(
            filled.get_or_compute(4, &mut (), |_| Err::<u32, _>(1)),
            Err(1)
        );
        for n in 10..10 * BLOCK as u32 {
            filled
                .get_or_compute(n, &mut (), |_| Ok::<_, ()>(n + 1))
                .ok();
        }
        assert_eq!(filled.get_or_compute(11, &mut (), |_| Err(())), Ok(12));
        assert_eq!(filled.get_or_compute(4, &mut (), |_| Ok::<_, ()>(5)), Ok(5));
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
