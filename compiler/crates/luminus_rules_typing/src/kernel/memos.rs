//! What the rules of typing keep beside the values: what may not end the
//! value of each binding holds (`holds.rs`), the members a provisional
//! binding leans on until the end of the block decides them
//! (`sequence.rs`, `writer/writes.rs`), and the binders the type of a
//! function calls through (`verdict.rs`).
//!
//! What a binding holds and what it leans on are kept by its local in
//! maps a checkpoint takes back (`TrailedMap`), so a local made again
//! after a rollback holds nothing; the binders a function type calls
//! through are what its key alone says, left to grow.
//!
//! Time: O(1) expected to keep and to read; a rollback O(what was kept
//! since its mark). Space: one entry for each binding that holds or
//! leans on something and each function type read.

use luminus_structures::Map;
use luminus_terms::Term;
use luminus_values::value::{Local, Source};

use crate::kernel::termination::holds::Holding;
use luminus_rules_block_in_work::entries::Leaned;
use luminus_structures::{Part, TrailMark, TrailedMap};

/// What the rules of typing keep beside the values, for one check.
pub(crate) struct TypingMemos {
    /// What may not end the value of each binding holds.
    // tidy(table): no answer: what may not end the value of each binding holds, by its local; a
    // checkpoint given up takes it back
    holdings: TrailedMap<Local, Holding>,
    /// The members each provisional binding leans on.
    // tidy(table): no answer: the members each provisional binding leans on, by its local; a
    // checkpoint given up takes them back
    leaned: TrailedMap<Local, Vec<Leaned>>,
    /// The binders the type of a function calls through, for each
    /// function type read: a range of `called_positions`.
    // tidy(table): an answer read again: the binders a function type calls through, read off its
    // term as written; a term is one id for its shape and is never taken back, so its key holds all
    // it read
    called: Map<(Source, Term), (u32, u32)>,
    called_positions: Vec<u32>,
}

/// What was kept at a checkpoint (`TypingMemos::mark`).
pub(crate) struct TypingMemosMark {
    holdings: TrailMark,
    leaned: TrailMark,
}

impl Default for TypingMemos {
    fn default() -> Self {
        Self::new()
    }
}

impl TypingMemos {
    /// The binders the type of a function calls through, where they were
    /// read. O(them).
    pub(crate) fn called_through(&self, key: (Source, Term)) -> Option<Vec<u32>> {
        let &(start, end) = self.called.get(&key)?;
        Some(self.called_positions[start as usize..end as usize].to_vec())
    }

    /// Keeps the binders the type of a function calls through. O(them).
    pub(crate) fn keep_called_through(&mut self, key: (Source, Term), called: &[u32]) {
        let start = self.called_positions.len() as u32;
        self.called_positions.extend_from_slice(called);
        let end = self.called_positions.len() as u32;
        self.called.insert(key, (start, end));
    }

    pub(super) fn new() -> Self {
        Self {
            holdings: TrailedMap::new(),
            leaned: TrailedMap::new(),
            called: Map::default(),
            called_positions: Vec::new(),
        }
    }

    /// Keeps what the value of a binding holds.
    pub(super) fn hold(&mut self, local: Local, holding: Holding) {
        self.holdings.insert(local, holding);
    }

    /// What the value of a binding holds.
    pub(super) fn holding(&self, local: Local) -> Option<&Holding> {
        self.holdings.get(&local)
    }

    /// Keeps the members a provisional binding leans on.
    pub(crate) fn lean(&mut self, local: Local, members: &[Leaned]) {
        self.leaned.insert(local, members.to_vec());
    }

    /// The members a provisional binding leans on, taken: the binding is
    /// set aside and leans on nothing from here.
    pub(super) fn take_leaned(&mut self, local: Local) -> Option<Vec<Leaned>> {
        self.leaned.remove(&local)
    }
}

/// Every field is named, so one added does not build until it says how
/// it comes back. O(1) to mark and to keep; going back O(what was kept
/// since).
impl Part for TypingMemos {
    type Mark = TypingMemosMark;

    fn mark(&mut self) -> TypingMemosMark {
        let Self {
            holdings,
            leaned,
            // What its key alone says, left to grow.
            called: _,
            called_positions: _,
        } = self;
        TypingMemosMark {
            holdings: holdings.mark(),
            leaned: leaned.mark(),
        }
    }

    fn keep(&mut self, mark: TypingMemosMark) {
        self.holdings.keep(mark.holdings);
        self.leaned.keep(mark.leaned);
    }

    fn back(&mut self, mark: TypingMemosMark) {
        self.holdings.back(mark.holdings);
        self.leaned.back(mark.leaned);
    }
}
