//! The layer of the search for proofs: the layer below it
//! (`state/layer.rs`) and what only the search and the layers above read:
//! the budget of the question in work, the calls whose conditions are
//! decided, whether the closure is asking the arithmetic, and the holes
//! that wait with what decides them again or says their error.
//!
//! **An attempt.** `mark_own` names each field and how it comes back: a
//! value a question sets by what it was, a stack by its length, a table
//! by its trail. O(the fields) to mark and O(what changed) to take back.

use luminus_rules::Value;
use luminus_rules::terms::Unknown;
use luminus_structures::TrailedMap;
use luminus_syntax::Statement;

use crate::asking::layer::Asking;
use crate::state::checker::Checker;
use crate::state::layer::{Reaches, layer};

/// The search for proofs at work over one block.
pub(crate) struct Searching<'s> {
    /// The layer below, which this layer reaches by dereference, and by
    /// this field where a borrow of it stands beside one of its own.
    pub(in crate::search) below: Asking<'s>,
    /// Whether the closure of decided equality is asking the arithmetic
    /// of two numbers (`search/equality.rs`): that hole does not ask the
    /// closure again.
    pub(crate) closing: bool,
    /// What the outermost goal the driver asks may still spend, with
    /// every goal asked while it is: one budget for the whole question
    /// (`search/deciders.rs`); none where no goal is asked.
    pub(crate) question_budget: Option<QuestionBudget>,
    /// The calls whose rules' conditions are being decided
    /// (`search/conditional.rs`): a condition asked again under itself,
    /// through the hypotheses that read the same call, is not taken up.
    pub(crate) conditions_asked: Vec<Value>,
    /// What this layer appends over the block.
    pub(crate) logs: Logs,
}

layer!(Searching, below: Asking, Mark, (), [Checker]);

/// A layer at or above the search, which code of the search is handed
/// where it runs code of a layer above.
pub(crate) trait ReachesSearching<'s>: crate::asking::layer::ReachesAsking<'s> {
    fn searching(&mut self) -> &mut Searching<'s>;
}

impl<'s, L: crate::asking::layer::ReachesAsking<'s> + Reaches<Searching<'s>>> ReachesSearching<'s>
    for L
{
    fn searching(&mut self) -> &mut Searching<'s> {
        self.reach()
    }
}

crate::state::logs::logs! {
    Logs, LogsMark;
    /// Each decided hole that waits, with the hypotheses of its scope it
    /// is decided again from (`search/deciders.rs`, `Kept`).
    kept_decisions: TrailedMap<Unknown, crate::search::deciders::Kept>,
    /// The holes a part left to the stages that say the part's own error
    /// where they fail (`search/deciders.rs`, `Failing`).
    hole_fails: TrailedMap<Unknown, crate::search::deciders::Failing>,
}

/// The budgets of one question of the driver of deciders, spent by the
/// goal asked and by every goal asked while it is: the questions proof
/// by cases asks (`Limits::splits`, `search/cases.rs`) and the operations of
/// every search of the arithmetic (`Limits::operations`, `search/decided.rs`).
#[derive(Clone, Copy)]
pub(crate) struct QuestionBudget {
    pub(crate) splits: u32,
    pub(crate) operations: u64,
}

impl QuestionBudget {
    /// One question of cases spent: whether one was left.
    pub(crate) fn split(&mut self) -> bool {
        let left = self.splits > 0;
        self.splits = self.splits.saturating_sub(1);
        left
    }
}

/// Where this layer stood as an attempt began, field by field
/// (`Searching::mark_own`).
pub(crate) struct Mark {
    closing: bool,
    question_budget: Option<QuestionBudget>,
    conditions_asked: usize,
    logs: LogsMark,
}

impl<'s> Searching<'s> {
    pub(crate) fn new(below: Asking<'s>) -> Self {
        Self {
            below,
            closing: false,
            question_budget: None,
            conditions_asked: Vec::new(),
            logs: Logs::default(),
        }
    }

    /// The layer below, where the walk is done.
    pub(crate) fn into_below(self) -> Checker<'s> {
        self.below.into_below()
    }

    /// Starts a statement with nothing in scope and nothing waiting
    /// (`state/checker.rs`, `start`): no hole of the one before waits.
    pub(crate) fn start(&mut self, statement: Statement<'s>, index: u32) {
        self.below.start(statement, index);
        self.logs.kept_decisions.clear();
    }

    /// A hole a part left to the stages says the part's own error where
    /// it fails (`search/deciders.rs`, `Failing`).
    pub(crate) fn fails_saying(
        &mut self,
        hole: Unknown,
        failing: crate::search::deciders::Failing,
    ) {
        self.logs.hole_fails.insert(hole, failing);
    }

    /// Marks every field of this layer as an attempt begins, each named
    /// with how it comes back. O(the fields).
    fn mark_own(&mut self) -> Mark {
        let Self {
            below: _,
            closing,
            question_budget,
            conditions_asked,
            logs,
        } = self;
        Mark {
            closing: *closing,
            question_budget: *question_budget,
            conditions_asked: conditions_asked.len(),
            logs: logs.mark(),
        }
    }

    fn keep_own(&mut self, mark: Mark) {
        self.logs.keep(mark.logs);
    }

    /// The search keeps no part in work.
    fn set_aside_own(&mut self, _: crate::state::checker::Parts) {}

    fn bring_back_own(&mut self, (): ()) {}

    fn back_own(&mut self, mark: Mark) {
        self.closing = mark.closing;
        self.question_budget = mark.question_budget;
        self.conditions_asked.truncate(mark.conditions_asked);
        self.logs.truncate(mark.logs);
    }
}
