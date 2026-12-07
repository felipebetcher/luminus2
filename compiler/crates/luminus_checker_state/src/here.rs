//! The statement in work, a part of the checker (`checker.rs`,
//! `Checker::here`): which statement of the file the walk stands in, what
//! the state read of it (`StatementFacts`), and the two settings a walk
//! puts for its extent, that the definition ends (`Finishing`) and the
//! rule that asked the check in work (`CheckAsked`). A place is read in
//! its own statement through this part (`written`), and a part of the
//! statement in work is placed by it (`place`).
//!
//! **An attempt.** What a part sets is marked by what it was: the name
//! with no type mentioned and whether the definition ends. The rest
//! changes only where a statement starts, which no attempt spans, or is
//! put back by whoever put it.
//!
//! Time: each method is O(1). Space: the statement and its facts.

use luminus_names::names::{At, Failure, Place, WrittenAt};
use luminus_reduced::{Node, Statement};
use luminus_structures::Part;

use crate::holder::HoldsChecker;

/// Which statement the walk stands in, and what the state read of it.
pub struct StatementInWork<'s> {
    /// The statements of the file, in which a place is read (`written`).
    statements: &'s [Statement<'s>],
    statement: Statement<'s>,
    index: u32,
    facts: StatementFacts<'s>,
    /// The definition in work ends (`luminus_checker`, `ends.rs`,
    /// `finish`): what is still open now is open for good. Set by
    /// `Finishing` alone.
    finishing: bool,
    /// The rule that asks the check in work of a part of its own: the
    /// place of the part, and the section of the rule. Set by
    /// `CheckAsked` alone.
    check_asked: Option<(Place, &'static str)>,
}

/// What the state reads of the statement in work, beside what the walk
/// holds of it (`luminus_checker`, `walk/root.rs`, `StatementWalk`): the
/// attributes it is written with and the name with no type it mentions.
/// A statement that starts makes it anew, so nothing of it outlives its
/// statement.
#[derive(Default)]
pub struct StatementFacts<'s> {
    /// The `n` of `budget(n)` on the statement, which the block states
    /// on what it defines.
    budget: Option<std::num::NonZeroU64>,
    /// Whether the statement is written `#[unfolds_only_when_closed]`,
    /// which the block states on the member it defines.
    only_when_closed: bool,
    /// The name with no type that the definition in work mentions, and
    /// where it failed where that is another block.
    mentions_untyped: Option<(&'s str, Option<Failure>)>,
}

/// What the crates above read of what the state read of the statement
/// in work.
impl<'s> StatementFacts<'s> {
    pub fn budget(&self) -> Option<std::num::NonZeroU64> {
        self.budget
    }

    pub fn only_when_closed(&self) -> bool {
        self.only_when_closed
    }

    pub fn mentions_untyped(&self) -> Option<&(&'s str, Option<Failure>)> {
        self.mentions_untyped.as_ref()
    }
}

/// Where the statement in work stood as an attempt began.
pub struct Mark<'s> {
    mentions_untyped: Option<(&'s str, Option<Failure>)>,
    finishing: bool,
}

impl<'s> StatementInWork<'s> {
    /// Standing in `statement`, a statement of the file whose statements
    /// are `statements`.
    pub(crate) fn new(statements: &'s [Statement<'s>], statement: Statement<'s>) -> Self {
        Self {
            statements,
            statement,
            index: 0,
            facts: StatementFacts::default(),
            finishing: false,
            check_asked: None,
        }
    }

    /// Starts a statement: nothing of the one before is read of it.
    pub(crate) fn start(&mut self, statement: Statement<'s>, index: u32) {
        self.statement = statement;
        self.index = index;
        self.finishing = false;
        self.facts = StatementFacts::default();
    }

    /// The place of a part of the statement in work.
    pub fn place(&self, at: At) -> Place {
        Place::new(self.index, at)
    }

    /// What a place names, read in its own statement: the one reading of
    /// a place a walk did not just make. O(1).
    pub fn written(&self, place: Place) -> WrittenAt<'s> {
        place.written_where(self.statements, (self.index, self.statement))
    }

    /// The node a place names where the walk stands in its statement, for
    /// what acts where the walk stands, as a search that writes in front
    /// of the statement in work; none in any other statement. Where the
    /// walk stands is a fact of the run, which no type holds, so this is
    /// read at run time.
    pub fn node_in_work(&self, place: Place) -> Option<Node> {
        if place.statement() != self.index {
            return None;
        }
        match self.written(place).at {
            At::Node(node) => Some(node),
            At::Text(_) | At::First(_) | At::Before(_) => None,
        }
    }

    pub fn statement(&self) -> Statement<'s> {
        self.statement
    }

    pub fn statement_index(&self) -> u32 {
        self.index
    }

    /// The statements of the file, by their number.
    pub fn statements(&self) -> &'s [Statement<'s>] {
        self.statements
    }

    pub fn statement_facts(&self) -> &StatementFacts<'s> {
        &self.facts
    }

    /// The statement is written `#[budget(n)]`.
    pub fn set_budget(&mut self, factor: std::num::NonZeroU64) {
        self.facts.budget = Some(factor);
    }

    /// The statement is written `#[unfolds_only_when_closed]`.
    pub fn set_only_when_closed(&mut self) {
        self.facts.only_when_closed = true;
    }

    /// The definition in work mentions a name with no type, failed where
    /// `failure` says when that is another block: the first one is kept.
    pub fn mentions(&mut self, written: &'s str, failure: Option<&Failure>) {
        self.facts
            .mentions_untyped
            .get_or_insert_with(|| (written, failure.cloned()));
    }

    /// Whether the definition in work ends (`Finishing`).
    pub fn is_finishing(&self) -> bool {
        self.finishing
    }

    /// The section of the rule that asked the check in work of the part
    /// at `place`, where one did (`CheckAsked`).
    pub fn check_asked_at(&self, place: Place) -> Option<&'static str> {
        self.check_asked
            .and_then(|(asked, section)| (asked == place).then_some(section))
    }

    /// Stands in another statement of the file, for what is said there.
    pub fn stand_in_statement(&mut self, statement: Statement<'s>, index: u32) {
        self.statement = statement;
        self.index = index;
    }

    /// Stands in `statement`, apart from the one in work, with nothing
    /// read of it yet: what stood, to put back (`put_back`).
    pub(crate) fn apart(
        &mut self,
        statement: Statement<'s>,
    ) -> (Statement<'s>, StatementFacts<'s>) {
        let statement = std::mem::replace(&mut self.statement, statement);
        (statement, std::mem::take(&mut self.facts))
    }

    /// Puts back what stood before a walk apart (`apart`).
    pub(crate) fn put_back(&mut self, (statement, facts): (Statement<'s>, StatementFacts<'s>)) {
        self.statement = statement;
        self.facts = facts;
    }
}

/// Every field is named in `mark`, with how it comes back. O(1).
impl<'s> Part for StatementInWork<'s> {
    type Mark = Mark<'s>;

    fn mark(&mut self) -> Mark<'s> {
        let Self {
            // A statement changes only where one starts, which no attempt
            // spans.
            statements: _,
            statement: _,
            index: _,
            facts,
            finishing,
            // Put back by the bracket that set it, on every path.
            check_asked: _,
        } = self;
        let StatementFacts {
            mentions_untyped,
            // Read once of the source where the statement starts.
            budget: _,
            only_when_closed: _,
        } = facts;
        Mark {
            mentions_untyped: mentions_untyped.clone(),
            finishing: *finishing,
        }
    }

    fn keep(&mut self, _: Mark<'s>) {}

    fn back(&mut self, mark: Mark<'s>) {
        self.facts.mentions_untyped = mark.mentions_untyped;
        self.finishing = mark.finishing;
    }
}

luminus_structures::field_setting!(
    /// The definition in work ends (`luminus_checker`, `ends.rs`,
    /// `finish`), for the extent of a walk (`luminus_structures`, `setting.rs`): what is still
    /// open there is open for good, so a rule that refuses for an unknown
    /// says it cannot be inferred (`luminus_checker_report`, `blame.rs`),
    /// and not past it.
    pub Finishing(bool) for ['s, L: HoldsChecker<'s>] L,
    |check| &mut check.checker().here.finishing
);

luminus_structures::field_setting!(
    /// The rule that asks a check of a part of its own, a comparison or
    /// that a block gives a value, for the extent of that check
    /// (`luminus_structures`, `setting.rs`): the place of the part and the
    /// section of the rule. A diagnostic names the rule that asked the
    /// check (`language/errors.md`, top), so a refusal of that check said
    /// at that place names that section, and one said anywhere else,
    /// inside the part, names its own (`luminus_checker_report`,
    /// `blame.rs`). A comparison owed keeps it, and is asked again under
    /// it (`unknowns.rs`, `Waits::Owed`), and so does the proof of a cast
    /// it wrote (`luminus_checker_search`, `deciders.rs`, `Failing`).
    pub CheckAsked(Option<(Place, &'static str)>) for ['s, L: HoldsChecker<'s>] L,
    |check| &mut check.checker().here.check_asked
);
