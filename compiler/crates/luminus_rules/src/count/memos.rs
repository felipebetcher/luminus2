//! What the count keeps of the bodies it read: what the body of each
//! function of the block in work ran, where it ran an action or leans
//! on a member not decided yet, the binders the type of their function
//! calls through, and whether a declared function is an action by its
//! type.
//!
//! What a body ran and the binders called through are maps a checkpoint
//! takes back (`TrailedMap`);
//! whether a function is an action by its type is what its key alone
//! says, left to grow.
//!
//! Time: O(1) expected to keep and to read; a rollback O(what was kept
//! since its mark). Space: one entry for each function read.

use luminus_structures::Map;
use luminus_terms::{Member, Term};
use luminus_values::value::{Local, Source};

use crate::count::action::Ran;
use luminus_work::trailed::{TrailMark, TrailedMap};

/// What the count keeps of the bodies it read, for one check.
pub(crate) struct CountMemos {
    /// What the body of each function of the block in work ran
    /// (`action.rs`).
    pub(crate) ran: TrailedMap<Term, Ran>,
    /// The binders that the type of their function calls through.
    called_through: TrailedMap<Local, ()>,
    /// Whether a declared function is an action by its type, by its block
    /// and its member.
    pub(crate) by_type: Map<(Source, Member), bool>,
}

/// What was kept at a checkpoint (`CountMemos::mark`).
pub(crate) struct CountMemosMark {
    ran: TrailMark,
    called_through: TrailMark,
}

impl CountMemos {
    pub(crate) fn new() -> Self {
        Self {
            ran: TrailedMap::new(),
            called_through: TrailedMap::new(),
            by_type: Map::default(),
        }
    }

    /// Keeps what the body of a function ran.
    pub(crate) fn keep_ran(&mut self, function: Term, ran: Ran) {
        self.ran.insert(function, ran);
    }

    /// Says that the type of its function calls through a binder.
    pub(crate) fn call_through(&mut self, local: Local) {
        self.called_through.insert(local, ());
    }

    /// Whether the type of its function calls through a binder.
    pub(crate) fn called_through(&self, local: Local) -> bool {
        self.called_through.get(&local).is_some()
    }

    /// From here to the matching `back` or `commit`, what is kept is
    /// trailed. O(1).
    pub(crate) fn mark(&mut self) -> CountMemosMark {
        CountMemosMark {
            ran: self.ran.mark(),
            called_through: self.called_through.mark(),
        }
    }

    /// Takes back what was kept since a mark. O(what was kept since).
    pub(crate) fn back(&mut self, mark: CountMemosMark) {
        self.ran.back(mark.ran);
        self.called_through.back(mark.called_through);
    }

    /// Keeps what was kept since a mark.
    pub(crate) fn commit(&mut self) {
        self.ran.commit();
        self.called_through.commit();
    }
}
