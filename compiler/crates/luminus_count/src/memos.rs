//! What the count keeps of the bodies it read: what the body of each
//! function of the block in work ran, where it ran an action or leans
//! on a member not decided yet, the binders the type of their function
//! calls through, and whether a declared function is an action by its
//! type.
//!
//! Each is a map a checkpoint takes back (`TrailedMap`): whether a
//! declared function is an action is read off its type by its key alone,
//! and that reading may read an unknown the attempt given up solved.
//!
//! Time: O(1) expected to keep and to read; a rollback O(what was kept
//! since its mark). Space: one entry for each function read.

use luminus_terms::{Member, Term};
use luminus_values::value::{Local, Source};

use crate::action::Ran;
use luminus_structures::{TrailMark, TrailedMap};

/// What the count keeps of the bodies it read, for one check.
pub struct CountMemos {
    /// What the body of each function of the block in work ran
    /// (`action.rs`).
    // tidy(table): an answer read again: what the body of each function of the block in work ran,
    // read off the body by its term; a checkpoint given up takes it back
    pub ran: TrailedMap<Term, Ran>,
    /// The binders that the type of their function calls through.
    // tidy(table): no answer: the binders the type of their function calls through, as the count
    // found them; a checkpoint given up takes them back
    called_through: TrailedMap<Local, ()>,
    /// Whether a declared function is an action by its type, by its block
    /// and its member.
    // tidy(table): an answer read again: whether a declared function is an action, read off its
    // type by its key alone; nothing is kept where the type waits on an unknown, and a checkpoint
    // given up takes back what was read since its mark
    pub by_type: TrailedMap<(Source, Member), bool>,
}

/// What was kept at a checkpoint (`CountMemos::mark`).
pub struct CountMemosMark {
    ran: TrailMark,
    called_through: TrailMark,
    by_type: TrailMark,
}

impl Default for CountMemos {
    fn default() -> Self {
        Self::new()
    }
}

impl CountMemos {
    pub fn new() -> Self {
        Self {
            ran: TrailedMap::new(),
            called_through: TrailedMap::new(),
            by_type: TrailedMap::new(),
        }
    }

    /// Keeps what the body of a function ran.
    pub fn keep_ran(&mut self, function: Term, ran: Ran) {
        self.ran.insert(function, ran);
    }

    /// Says that the type of its function calls through a binder.
    pub fn call_through(&mut self, local: Local) {
        self.called_through.insert(local, ());
    }

    /// Whether the type of its function calls through a binder.
    pub fn called_through(&self, local: Local) -> bool {
        self.called_through.get(&local).is_some()
    }

    /// From here to the matching `back` or `commit`, what is kept is
    /// trailed. O(1).
    pub fn mark(&mut self) -> CountMemosMark {
        CountMemosMark {
            ran: self.ran.mark(),
            called_through: self.called_through.mark(),
            by_type: self.by_type.mark(),
        }
    }

    /// Takes back what was kept since a mark. O(what was kept since).
    pub fn back(&mut self, mark: CountMemosMark) {
        self.ran.back(mark.ran);
        self.called_through.back(mark.called_through);
        self.by_type.back(mark.by_type);
    }

    /// Keeps what was kept since a mark.
    pub fn commit(&mut self, mark: CountMemosMark) {
        self.ran.commit(mark.ran);
        self.called_through.commit(mark.called_through);
        self.by_type.commit(mark.by_type);
    }
}
