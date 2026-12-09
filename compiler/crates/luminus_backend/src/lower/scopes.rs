//! The blocks open in the walk of a body (`body.rs`, The stack): a
//! sequence, an arm's body, a loop's body and the function's body, from
//! the outermost. Each says whether a cell was made in it, of a local with
//! an address or of `alloca`, which lives to its end, and the stack
//! pointer saved before its first cell of the stack, which every way out
//! of it sets back.
//!
//! Time: O(1) for each block opened or closed and each cell; O(the
//! blocks past a depth) for the stack pointer a jump out of them sets
//! back. Space: one entry for each block open.

use crate::code::function::Value;
use crate::lower::not_lowered::NotLowered;
use luminus_structures::Id;

#[derive(Default)]
pub(super) struct Scopes {
    open: Vec<Scope>,
    /// How many of the blocks open hold a cell.
    holding: usize,
}

#[derive(Clone, Copy, Default)]
struct Scope {
    holds_cell: bool,
    saved: Option<Id<Value>>,
}

impl Scopes {
    pub(super) fn open(&mut self) {
        self.open.push(Scope::default());
    }

    /// Closes the innermost block: the stack pointer its end sets back,
    /// where a cell of the stack was made in it.
    pub(super) fn close(&mut self) -> Result<Option<Id<Value>>, NotLowered> {
        let scope = self
            .open
            .pop()
            .ok_or(NotLowered::Fault("a scope closed that is not open"))?;
        self.holding -= usize::from(scope.holds_cell);
        Ok(scope.saved)
    }

    /// How many blocks are open.
    pub(super) fn depth(&self) -> usize {
        self.open.len()
    }

    /// A cell made in the innermost block, of the stack or not: whether
    /// the stack pointer is to be saved before it, as the first cell of
    /// the stack of the block.
    pub(super) fn cell(&mut self, of_stack: bool) -> Result<bool, NotLowered> {
        let scope = self
            .open
            .last_mut()
            .ok_or(NotLowered::Fault("a cell in no block"))?;
        if !scope.holds_cell {
            scope.holds_cell = true;
            self.holding += 1;
        }
        Ok(of_stack && scope.saved.is_none())
    }

    /// The stack pointer saved before the first cell of the stack of the
    /// innermost block.
    pub(super) fn save(&mut self, saved: Id<Value>) {
        if let Some(scope) = self.open.last_mut() {
            scope.saved = Some(saved);
        }
    }

    /// Whether a block that holds a cell is open: a call then is in no
    /// tail position, since it may read the cell (`compilation.md`,
    /// Control).
    pub(super) fn cells_live(&self) -> bool {
        self.holding > 0
    }

    /// The stack pointer a way out of the blocks past the first `depth`
    /// sets back: that of the outermost of them that made a cell of the
    /// stack.
    pub(super) fn saved_past(&self, depth: usize) -> Option<Id<Value>> {
        self.open
            .get(depth..)
            .unwrap_or_default()
            .iter()
            .find_map(|scope| scope.saved)
    }
}
