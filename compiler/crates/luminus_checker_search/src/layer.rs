//! The layer of the search for proofs: the layer below it
//! (`luminus_checker_state`, `layer.rs`) and what only the search and the layers above read:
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

use luminus_checker_asking::layer::Asking;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::layer::Reaches;

/// The search for proofs at work over one block.
// tidy(layer): the layer of the search for proofs, which reaches `Asking`
// tidy(scope table): a layer of the checker, kept across the steps of the walk
pub struct Searching<'s> {
    /// The layer below, which this layer reaches by dereference, and by
    /// this field where a borrow of it stands beside one of its own.
    pub(crate) below: Asking<'s>,
    /// Whether the closure of decided equality is asking the arithmetic
    /// of two numbers (`equality.rs`): that hole does not ask the
    /// closure again. Set by `Closing` alone.
    closing: bool,
    /// What the outermost goal the driver asks may still spend, with
    /// every goal asked while it is: one budget for the whole question
    /// (`deciders.rs`); none where no goal is asked.
    pub(crate) question_budget: Option<QuestionBudget>,
    /// The goals and calls in work on the path of the search, the
    /// outermost first, each with what is being decided of it
    /// (`conditional.rs`, `InWork`): a condition asked again under
    /// itself, through the hypotheses that read the same call, is not
    /// taken up, and a goal asked again in the scope of one in work is
    /// that question.
    pub(crate) in_work: Vec<(Value, crate::conditional::InWork)>,
    /// What this layer appends over the block.
    pub(crate) logs: Logs,
}

luminus_checker_state::layer!(Searching, below: Asking, [Checker]);

/// A layer at or above the search, which code of the search is handed
/// where it runs code of a layer above.
pub trait ReachesSearching<'s>: luminus_checker_asking::layer::ReachesAsking<'s> {
    fn searching(&mut self) -> &mut Searching<'s>;
}

impl<'s, L: luminus_checker_asking::layer::ReachesAsking<'s> + Reaches<Searching<'s>>>
    ReachesSearching<'s> for L
{
    fn searching(&mut self) -> &mut Searching<'s> {
        self.reach()
    }
}

// tidy(scope table): the logs of a layer, kept across the steps of the walk
luminus_checker_state::logs! {
    Logs, LogsMark;
    /// Each decided hole that waits, with the hypotheses of its scope it
    /// is decided again from (`deciders.rs`, `Kept`).
    // tidy(table): no answer: the hypotheses of the scope a hole that waits is decided again from,
    // kept when it waited
    kept_decisions: TrailedMap<Unknown, crate::deciders::Kept>,
    /// The holes a part left to the stages that say the part's own error
    /// where they fail (`deciders.rs`, `Failing`).
    // tidy(table): no answer: what a hole a part left to the stages says where it fails
    hole_fails: TrailedMap<Unknown, crate::deciders::Failing>,
}

luminus_structures::field_setting!(
    /// The closure of decided equality asks the arithmetic, for the
    /// extent of a walk (`luminus_structures`, `setting.rs`).
    pub(crate) Closing(bool) for ['s] Searching<'s>,
    |check| &mut check.closing
);

// tidy(decides question_budget): the setting of the budget, which only searching puts
// (BudgetOfTheQuestion)
luminus_structures::field_setting!(
    /// The budget of the question in work, which the outermost goal
    /// makes for the extent of its asking (`luminus_structures`,
    /// `setting.rs`; `deciders.rs`, `searching`): a goal asked while it
    /// is spends from it, and none stands after.
    pub(crate) BudgetOfTheQuestion(Option<QuestionBudget>) for ['s, L: ReachesSearching<'s>] L,
    |check| &mut check.searching().question_budget
);

/// The budgets of one question of the driver of deciders, spent by the
/// goal asked and by every goal asked while it is: the questions proof
/// by cases asks (`Limits::splits`, `cases.rs`) and the operations of
/// every search of the arithmetic (`Limits::operations`, `decided.rs`).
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
pub struct Mark {
    closing: bool,
    question_budget: Option<QuestionBudget>,
    in_work: usize,
    logs: LogsMark,
}

impl<'s> Searching<'s> {
    /// Whether the closure of decided equality is asking the arithmetic
    /// (`Closing`).
    pub(crate) fn is_closing(&self) -> bool {
        self.closing
    }

    pub fn new(below: Asking<'s>) -> Self {
        Self {
            below,
            closing: false,
            question_budget: None,
            in_work: Vec::new(),
            logs: Logs::default(),
        }
    }

    /// A hole a part left to the stages says the part's own error where
    /// it fails (`deciders.rs`, `Failing`).
    pub fn fails_saying(&mut self, hole: Unknown, failing: crate::deciders::Failing) {
        self.logs.hole_fails.insert(hole, failing);
    }
}

impl<'s> luminus_checker_state::layer::OwnFields<'s> for Searching<'s> {
    type OwnMark = Mark;
    type OwnAside = ();

    /// Marks every field of this layer as an attempt begins, each named
    /// with how it comes back. O(the fields).
    fn mark_own(&mut self) -> Self::OwnMark {
        let Self {
            below: _,
            closing,
            question_budget,
            in_work,
            logs,
        } = self;
        Mark {
            closing: *closing,
            question_budget: *question_budget,
            in_work: in_work.len(),
            logs: logs.mark(),
        }
    }

    fn keep_own(&mut self, mark: Self::OwnMark) {
        self.logs.keep(mark.logs);
    }

    // tidy(decides question_budget): the budget as it stood where an attempt began, which an
    // attempt given up comes back to
    fn back_own(&mut self, mark: Self::OwnMark) {
        self.closing = mark.closing;
        self.question_budget = mark.question_budget;
        self.in_work.truncate(mark.in_work);
        self.logs.truncate(mark.logs);
    }

    /// The search keeps no part in work.
    fn set_aside_own(&mut self, _: luminus_checker_state::checker::Parts) {}

    fn bring_back_own(&mut self, (): ()) {}

    /// Starts a statement with nothing in scope and nothing waiting
    /// (`CheckerLayer::start_statement`): no hole of the one before waits.
    fn statement_starts_own(&mut self) {
        self.logs.kept_decisions.clear();
    }
}
