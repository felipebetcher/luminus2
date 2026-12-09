//! What the search for proofs keeps over the block (`SearchKept`): the
//! budget of the question in work, the calls whose conditions are
//! decided, the answers of conditions kept at the levels of the search
//! (`conditions_kept.rs`), whether the closure is asking the arithmetic,
//! and the holes
//! that wait with what decides them again or says their error. And the
//! view a function of this crate is given (`Searching`): the checker,
//! what the askers keep, and this part, one `&mut` each, which whoever
//! holds them lends (`HoldsSearching`).
//!
//! **An attempt.** `SearchKept::mark` names each field and how it comes
//! back: a value a question sets by what it was, a stack by its length, a
//! table by its trail. O(the fields) to mark and O(what changed) to take
//! back. The view marks this part with those below (`Driver`).

use crate::goal::Given;
use luminus_diagnostics::{Code, Message};
use luminus_rules::Value;
use luminus_rules::terms::Unknown;
use luminus_structures::Part;
use luminus_structures::TrailedMap;

use luminus_checker_asking::view::{Asking, AskingKept, HoldsAsking};
use luminus_checker_state::checker::{Checker, Parts};
use luminus_checker_state::holder::HoldsChecker;
use luminus_rules::ConversionReads;

/// What the search for proofs keeps over one block.
pub struct SearchKept {
    /// Whether the closure of decided equality is asking the arithmetic
    /// of two numbers (`equality/`): that hole does not ask the
    /// closure again. Set by `Closing` alone.
    closing: bool,
    /// What the outermost goal the driver asks may still spend, with
    /// every goal asked while it is: one budget for the whole question
    /// (`driver.rs`); none where no goal is asked.
    pub(crate) question_budget: Option<QuestionBudget>,
    /// The goals and calls in work on the path of the search, the
    /// outermost first, each with what is being decided of it
    /// (`in_work.rs`, `InWork`): a condition asked again under
    /// itself, through the hypotheses that read the same call, is not
    /// taken up, and a goal asked again in the scope of one in work is
    /// that question.
    in_work: Vec<(Value, crate::in_work::InWork)>,
    /// The answers of the conditions of rules kept at the levels of the
    /// search on its path (`conditions_kept.rs`).
    pub(crate) conditions: crate::conditions_kept::ConditionsKept<crate::answer::ConditionAnswer>,
    /// The proofs written at holes, by the shape of their goal
    /// (`proofs_kept.rs`).
    proofs: crate::proofs_kept::ProofsKept,
    /// What this part appends over the block.
    logs: Logs,
    /// The way from a decider back up to the driver (`goal.rs`,
    /// `DriverAbove`): set where the part is made, and never changed.
    driver_above: crate::goal::DriverAbove,
    /// The hypotheses the goals of the question in work were given,
    /// read for the next (`hypotheses_read.rs`); none while a goal reads
    /// it, and none between questions.
    hypotheses_read: Option<crate::hypotheses_read::HypothesesRead>,
}

/// What a function of the search is given: the checker, what the
/// askers keep, and what the search keeps.
pub struct Searching<'c, 's> {
    pub checker: &'c mut Checker<'s>,
    pub asking: &'c mut AskingKept<'s>,
    pub searching: &'c mut SearchKept,
}

/// Whoever holds what the search reads, which code of this crate is
/// handed where it runs code of a crate above: it lends the view.
pub trait HoldsSearching<'s>: HoldsAsking<'s> {
    fn searching(&mut self) -> Searching<'_, 's>;
}

luminus_checker_state::logs! {
    Logs, LogsMark;
    /// Each decided hole that waits, with the hypotheses of its scope it
    /// is decided again from (`Kept`).
    // tidy(table): no answer: the hypotheses of the scope a hole that waits is decided again from,
    // kept when it waited
    kept_decisions: TrailedMap<Unknown, Kept>,
    /// The holes a part left to the stages that say the part's own error
    /// where they fail (`Failing`).
    // tidy(table): no answer: what a hole a part left to the stages says where it fails
    hole_fails: TrailedMap<Unknown, crate::view::Failing>,
}

luminus_structures::field_setting!(
    /// The closure of decided equality asks the arithmetic, for the
    /// extent of a walk (`luminus_structures`, `setting.rs`).
    pub Closing(bool) for ['c, 's] Searching<'c, 's>,
    |check| &mut check.searching.closing
);

// tidy(decides question_budget): the setting of the budget, which only searching puts
// (BudgetOfTheQuestion)
luminus_structures::field_setting!(
    /// The budget of the question in work, which the outermost goal
    /// makes for the extent of its asking (`luminus_structures`,
    /// `setting.rs`; `driver.rs`, `searching`): a goal asked while it
    /// is spends from it, and none stands after.
    pub BudgetOfTheQuestion(Option<QuestionBudget>) for ['s, L: HoldsSearching<'s>] L,
    |check| &mut check.searching().searching.question_budget
);

/// The budgets of one question of the driver of deciders, spent by the
/// goal asked and by every goal asked while it is: the questions proof
/// by cases asks (`Limits::splits`, `cases.rs`) and the operations of
/// every search of the arithmetic (`Limits::operations`, `decided.rs`).
#[derive(Clone, Copy)]
pub struct QuestionBudget {
    splits: u32,
    operations: u64,
}

impl QuestionBudget {
    /// The budget of a question as the limits of the run give it.
    pub fn new(splits: u32, operations: u64) -> Self {
        Self { splits, operations }
    }

    /// The operations left to the searches of the arithmetic, which each
    /// spends from in place.
    pub fn operations(&mut self) -> &mut u64 {
        &mut self.operations
    }

    /// One question of cases spent: whether one was left.
    pub fn split(&mut self) -> bool {
        let left = self.splits > 0;
        self.splits = self.splits.saturating_sub(1);
        left
    }
}

/// Where this part stood as an attempt began, field by field
/// (`SearchKept::mark`).
pub struct Mark {
    closing: bool,
    question_budget: Option<QuestionBudget>,
    in_work: usize,
    conditions: usize,
    proofs: usize,
    logs: LogsMark,
}

impl SearchKept {
    /// Whether the closure of decided equality is asking the arithmetic
    /// (`Closing`).
    pub fn is_closing(&self) -> bool {
        self.closing
    }

    /// The part, empty, with the way back up to the driver
    /// (`driver.rs`, `search_kept`).
    pub fn with_driver_above(driver_above: crate::goal::DriverAbove) -> Self {
        Self {
            closing: false,
            question_budget: None,
            in_work: Vec::new(),
            conditions: crate::conditions_kept::ConditionsKept::default(),
            proofs: crate::proofs_kept::ProofsKept::default(),
            logs: Logs::default(),
            driver_above,
            hypotheses_read: None,
        }
    }

    /// The hypotheses the goals of the question in work were given, read
    /// under `refinement`, for a goal to read its own over (`begin`), or
    /// a reading of none where they were read under another or none is
    /// kept. The goal gives it back (`hypotheses_read_back`). O(1).
    pub fn hypotheses_read(
        &mut self,
        refinement: Option<luminus_rules::Refinement>,
    ) -> crate::hypotheses_read::HypothesesRead {
        match self.hypotheses_read.take() {
            Some(read) if read.refinement() == refinement => read,
            Some(_) | None => crate::hypotheses_read::HypothesesRead::new(refinement),
        }
    }

    /// A goal gives back the hypotheses it read, those it was given and
    /// nothing of its own (`HypothesesRead::back_to_given`). O(what it
    /// read of its own).
    pub fn hypotheses_read_back(&mut self, mut read: crate::hypotheses_read::HypothesesRead) {
        read.back_to_given();
        self.hypotheses_read = Some(read);
    }

    /// The outermost question ends: an unknown may be solved before the
    /// next, and a hypothesis read so would read otherwise.
    pub fn question_ends(&mut self) {
        self.hypotheses_read = None;
    }

    /// The way from a decider back up to the driver (`goal.rs`,
    /// `DriverAbove`).
    pub fn driver_above(&self) -> crate::goal::DriverAbove {
        self.driver_above
    }

    /// Keeps the proof written at a hole of a goal of the shape `shape`,
    /// in the scope `scope`, which read no refinement deeper than `under`
    /// (`proofs_kept.rs`). O(1).
    pub fn keep_proof(
        &mut self,
        shape: u32,
        proof: Value,
        under: Option<luminus_rules::Refinement>,
        scope: luminus_checker_asking::unify::ScopeEntered,
    ) {
        self.proofs.keep(shape, proof, under, scope);
    }

    /// The latest proof kept of a goal of the shape `shape`, with the
    /// refinement it read under and the scope of its hole, which the
    /// asker reads it only where the one is in force and the other begins
    /// its scope (`proofs_kept.rs`). O(1).
    pub fn proof_of_shape(
        &self,
        shape: u32,
    ) -> Option<(
        Value,
        Option<luminus_rules::Refinement>,
        luminus_checker_asking::unify::ScopeEntered,
    )> {
        self.proofs.of_shape(shape)
    }

    /// The budget of the question in work, none where no goal is asked
    /// (`BudgetOfTheQuestion`).
    // tidy(decides question_budget): the one reader of the budget, for the driver's refusals
    pub fn question_budget(&self) -> Option<&QuestionBudget> {
        self.question_budget.as_ref()
    }

    /// What a hole a part left to the stages says where it fails, where
    /// the part said one (`Failing`).
    pub fn failing(&self, hole: Unknown) -> Option<Failing> {
        self.logs.hole_fails.get(&hole).cloned()
    }

    /// The questions in work on the path of the search, the outermost
    /// first (`in_work.rs`).
    pub fn in_work(&self) -> &[(Value, crate::in_work::InWork)] {
        &self.in_work
    }

    /// A question put in work, until `work_done` (`in_work.rs`,
    /// `working`).
    pub(crate) fn work_on(&mut self, value: Value, in_work: crate::in_work::InWork) {
        self.in_work.push((value, in_work));
    }

    /// The innermost question in work taken out (`in_work.rs`,
    /// `working`).
    pub(crate) fn work_done(&mut self) {
        self.in_work.pop();
    }

    /// The hypotheses of the scope a hole that waits kept where it waited
    /// first, to be decided again from them (`Kept`).
    pub fn kept_hypotheses(&self, hole: Unknown) -> Option<Given> {
        self.logs
            .kept_decisions
            .get(&hole)
            .map(|kept| kept.hypotheses.clone())
    }

    /// A hole that waits keeps the hypotheses of its scope, where it
    /// waits first (`Kept`).
    pub fn keep_hypotheses(&mut self, hole: Unknown, scope: &[(Value, Value)]) {
        self.logs.kept_decisions.insert_absent(hole, || Kept {
            hypotheses: scope.into(),
        });
    }

    /// it fails (`Failing`).
    pub fn fails_saying(&mut self, hole: Unknown, failing: crate::view::Failing) {
        self.logs.hole_fails.insert(hole, failing);
    }

    /// Starts a statement: no hole of the one before waits, and no answer
    /// of a condition it found is read.
    pub fn statement_starts(&mut self) {
        self.logs.kept_decisions.clear();
        self.conditions.statement_starts();
    }
}

/// `walk` as one level of the search (`conditions_kept.rs`): the answers
/// of conditions it keeps are read by what it asks, and dropped after it
/// on every path, but where it is the outermost, whose answers the
/// statement keeps.
pub fn level<'c, 's, R>(
    check: &mut Searching<'c, 's>,
    walk: impl FnOnce(&mut Searching<'c, 's>) -> R,
) -> R {
    let locals = check.checker.rules.locals_made();
    let begins = check.searching.conditions.begin(locals);
    let walked = walk(check);
    check.searching.conditions.end(begins);
    walked
}

/// Every field is named in `mark`, with how it comes back.
impl Part for SearchKept {
    type Mark = Mark;

    fn mark(&mut self) -> Mark {
        let Self {
            closing,
            question_budget,
            in_work,
            conditions,
            proofs,
            logs,
            // Set where the part is made, and never changed.
            driver_above: _,
            // Dropped where an attempt is given up (`back`).
            hypotheses_read: _,
        } = self;
        Mark {
            closing: *closing,
            question_budget: *question_budget,
            in_work: in_work.len(),
            conditions: conditions.len(),
            proofs: proofs.len(),
            logs: logs.mark(),
        }
    }

    fn keep(&mut self, mark: Mark) {
        self.logs.keep(mark.logs);
    }

    // tidy(decides question_budget): the budget as it stood where an attempt began, which an
    // attempt given up comes back to
    fn back(&mut self, mark: Mark) {
        self.closing = mark.closing;
        self.question_budget = mark.question_budget;
        self.in_work.truncate(mark.in_work);
        self.conditions.truncate(mark.conditions);
        self.proofs.truncate(mark.proofs);
        self.logs.back(mark.logs);
        // The reading kept where the attempt began keeps what it had read
        // then; one made since may read values the attempt made, and
        // goes. One a goal reads now is out, and that goal gives it back.
        // The values the attempt made are taken back and their handles
        // given again, which the reading's tables would read as the
        // values they held (`hypotheses_read.rs`).
        self.hypotheses_read = None;
    }
}

/// The view lends itself again, for as long as it is borrowed.
impl<'s> HoldsSearching<'s> for Searching<'_, 's> {
    fn searching(&mut self) -> Searching<'_, 's> {
        Searching {
            checker: self.checker,
            asking: self.asking,
            searching: self.searching,
        }
    }
}

/// The view lends the askers' view.
impl<'s> HoldsAsking<'s> for Searching<'_, 's> {
    fn asking(&mut self) -> Asking<'_, 's> {
        Asking {
            checker: self.checker,
            asking: self.asking,
        }
    }
}

/// An attempt over the view marks each part it holds, and ends them in
/// the same order.
impl<'s> luminus_rules::Driver<'s> for Searching<'_, 's> {
    type Mark = (
        Mark,
        luminus_checker_asking::view::Mark,
        <Checker<'s> as luminus_rules::Driver<'s>>::Mark,
    );

    fn before_attempt(&mut self) {
        self.checker.before_attempt();
    }

    fn attempt_marks(&mut self) -> Self::Mark {
        (
            self.searching.mark(),
            self.asking.mark(),
            self.checker.attempt_marks(),
        )
    }

    fn attempt_ends(&mut self) {
        self.checker.attempt_ends();
    }

    fn attempt_kept(&mut self, (searching, asking, checker): Self::Mark) {
        self.searching.keep(searching);
        self.asking.keep(asking);
        self.checker.attempt_kept(checker);
    }

    fn attempt_given_up(&mut self, (searching, asking, checker): Self::Mark) {
        self.searching.back(searching);
        self.asking.back(asking);
        self.checker.attempt_given_up(checker);
    }

    fn after_given_up(&mut self) {
        self.checker.after_given_up();
    }
}

/// The view lends the rules' stack of the check.
impl<'s> luminus_rules::Layer<'s> for Searching<'_, 's> {
    fn steps(&mut self) -> luminus_rules::Steps<'_, 's> {
        luminus_rules::Layer::steps(&mut self.checker.rules)
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        luminus_rules::Layer::walk_stack(&mut self.checker.rules)
    }
}

/// The view lends the view of typing of the check.
impl<'s> luminus_rules::HoldsTyping<'s> for Searching<'_, 's> {
    #[inline]
    fn typing(&mut self) -> luminus_rules::Typing<'_, 's> {
        self.checker.rules.typing()
    }
}

/// The search keeps no part in work; those below are set aside.
impl<'s> HoldsChecker<'s> for Searching<'_, 's> {
    fn checker(&mut self) -> &mut Checker<'s> {
        self.checker
    }

    type Aside = luminus_checker_asking::view::Aside<'s>;

    fn set_aside(&mut self, parts: Parts) -> Self::Aside {
        self.asking.set_aside(parts)
    }

    fn bring_back(&mut self, aside: Self::Aside) {
        self.asking.bring_back(aside);
    }
}

/// The hypotheses of the scope a hole that waits keeps, to be decided
/// again from them where it was made (`luminus_checker_asking`, `unify.rs`, `in_own_scope`).
#[derive(Clone)]
pub(crate) struct Kept {
    hypotheses: Given,
}

/// What a hole that a part left to the stages says where its decider
/// fails: the part's own error, in place of the decider's, since the
/// part stood for it while the hole waited.
#[derive(Clone)]
pub enum Failing {
    /// The fit of a literal at the type expected of it, whether or not
    /// the checker computes it (`luminus_checker`, `literals.rs`, `converted`): LUS2015.
    Literal(Value),
    /// The proof of a cast between two types, found and expected
    /// (`luminus_checker_tokens`, `proof_casts.rs`, `waiting_proof`): LUS2001 of them,
    /// in the section of the rule that asked the cast
    /// (`luminus_checker_state`, `CheckAsked`), Equal types where none
    /// of its own did.
    Cast(Value, Value, &'static str),
    /// What the part says, with the section of its rule (`luminus_checker`, `rows.rs`, the
    /// proof a `match` on a class of a quotient owes).
    Said(Code, &'static str, Message),
}
