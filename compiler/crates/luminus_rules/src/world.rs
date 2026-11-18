//! The world of a language: what its rules read and write beside the
//! engine, as the kernel's block in work and the arenas of its values.
//!
//! A rule is handed a shared handle to it when it starts, and reaches it
//! only through `World::with`. The closure given there cannot hold an
//! `.await`, as `#[rule]` makes an await a `yield` and a closure cannot
//! yield; so no borrow of the world lasts while a rule waits, and the
//! rules that interleave never hold it at once. A `with` inside another
//! is refused when it runs: what the outer one holds is passed down.
//!
//! Time: O(1) to reach it.

use std::cell::RefCell;

pub struct World<W>(RefCell<W>);

impl<W> World<W> {
    pub fn new(world: W) -> Self {
        World(RefCell::new(world))
    }

    /// Runs `work` on the world.
    ///
    /// # Panics
    ///
    /// Inside another `with` of the same world.
    pub fn with<T>(&self, work: impl FnOnce(&mut W) -> T) -> T {
        work(&mut self.0.borrow_mut())
    }

    pub fn into_inner(self) -> W {
        self.0.into_inner()
    }
}
