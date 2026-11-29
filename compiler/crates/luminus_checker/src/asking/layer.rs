//! The layer of the readers and askers of the rules: the layer below it
//! (`state/layer.rs`) and what only the askers and the layers above
//! read: the heads of the loops, the chain of goals the table of
//! instances gave, the hypotheses of the scope, and the bindings and
//! comparisons that wait for the end of the block.
//!
//! **An attempt.** `mark_own` names each field and how it comes back: a
//! table changed in place by its trail, a log by its length.
//! O(the fields) to mark and O(what changed) to take back.

use luminus_rules::Value;
use luminus_rules::terms::Unknown;
use luminus_structures::{TrailMark, TrailedMap};
use luminus_syntax::Statement;

use crate::asking::heads::Heads;
use crate::state::checker::Checker;
use crate::state::layer::{Layer, Reaches, layer};
use crate::state::logs::Appended;

/// The readers and askers of the rules at work over one block.
pub(crate) struct Asking<'s> {
    /// The layer below, which this layer reaches by dereference, and by
    /// this field where a borrow of it stands beside one of its own.
    pub(in crate::asking) below: Checker<'s>,
    /// The heads of the loops, in work or decided (`asking/heads.rs`).
    pub(crate) heads: Heads<'s>,
    /// Each premise of an instance the table gave, an unknown, with the
    /// unknown the instance was given to and the slot and the type of
    /// that one's goal: the chain of goals (`asking/instances.rs`, `from_table`).
    pub(crate) premises: TrailedMap<Unknown, (Unknown, luminus_names::names::Slot, Value)>,
    /// What this layer appends over the block.
    pub(crate) logs: Logs,
}

layer!(Asking, below: Checker, Mark, []);

/// A layer at or above the askers, which code of this layer is handed
/// where it runs code of a layer above.
pub(crate) trait ReachesAsking<'s>: Layer<'s> {
    fn asking(&mut self) -> &mut Asking<'s>;
}

impl<'s, L: Layer<'s> + Reaches<Asking<'s>>> ReachesAsking<'s> for L {
    fn asking(&mut self) -> &mut Asking<'s> {
        self.reach()
    }
}

crate::state::logs::logs! {
    Logs, LogsMark;
    /// The bindings whose values wait for the end of the block, which
    /// decides the members their calls lean on (`in_front::decided_late`).
    late: Appended<luminus_rules::Late>,
    /// The comparisons that wait on one of those values at the end of
    /// their statement, asked again when the block ends.
    late_comparisons: Appended<crate::state::checker::LateComparison>,
    /// The hypotheses of the scope, by the head of their type
    /// (`asking/unify.rs`, `Hypotheses`).
    hypotheses: crate::asking::unify::Hypotheses,
}

/// Where this layer stood as an attempt began, field by field
/// (`Asking::mark_own`).
pub(crate) struct Mark {
    heads: TrailMark,
    premises: TrailMark,
    logs: LogsMark,
}

impl<'s> Asking<'s> {
    pub(crate) fn new(below: Checker<'s>) -> Self {
        Self {
            below,
            heads: Heads::default(),
            premises: TrailedMap::default(),
            logs: Logs::default(),
        }
    }

    /// The layer below, where the walk is done.
    pub(crate) fn into_below(self) -> Checker<'s> {
        self.below
    }

    /// Starts a statement with nothing in scope and nothing waiting
    /// (`state/checker.rs`, `start`).
    pub(crate) fn start(&mut self, statement: Statement<'s>, index: u32) {
        crate::state::checker::start(&mut self.below, statement, index);
    }

    /// Marks every field of this layer as an attempt begins, each named
    /// with how it comes back. O(the fields).
    fn mark_own(&mut self) -> Mark {
        let Self {
            below: _,
            heads,
            premises,
            logs,
        } = self;
        Mark {
            heads: heads.mark(),
            premises: premises.mark(),
            logs: logs.mark(),
        }
    }

    fn keep_own(&mut self, mark: Mark) {
        self.heads.commit();
        self.premises.commit();
        self.logs.keep(mark.logs);
    }

    fn back_own(&mut self, mark: Mark) {
        self.heads.back(mark.heads);
        self.premises.back(mark.premises);
        self.logs.truncate(mark.logs);
    }
}
