//! The answers of the conditions of rules (`luminus_checker_theories`,
//! `conditional.rs`, `decided`) kept at the level of the search that
//! found them, and read by every part and branch below it; those of the
//! outermost level kept for the statement, and read by each goal of it
//! asked later. This module holds the answers and their levels; the
//! search names what an answer is (`answer.rs`, `ConditionAnswer`),
//! reads them (`goal.rs`, `Goal::answer_kept`), keeps them
//! (`Goal::keep_answer`) and marks a level (`view.rs`, `level`).
//!
//! **A level** is the extent of one goal the driver asks (`driver.rs`,
//! `proved`): `level` marks where its answers begin and drops them on
//! every path out, but where it is the outermost. A branch of a proof by
//! cases and a part of a goal are asked of `proved` again inside the
//! level of their goal, so they read its answers, and a sibling's answers
//! are gone before it is asked. An attempt given up drops what it kept
//! (`SearchKept::mark`). z3 keeps an instance of a quantifier for the
//! scope it was made at and every scope below it in the same way
//! (`src/smt/qi_queue.cpp`, `push_scope`, `pop_scope`).
//!
//! **The statement** keeps the answers of its outermost levels until the
//! next statement starts (`SearchKept::statement_starts`). Between two
//! of its goals a block or a branch ends, a token is used up, a fact is
//! given back, a local is written: a later goal's scope is not the
//! earlier one's. A goal reads the list of its hypotheses, and the
//! tokens of its scope and their facts through the index of the scope
//! (`luminus_checker_asking`, `unify.rs`, `Hypotheses`), which no list
//! shows. So an answer of the statement is read where the hypotheses it
//! was found under begin the asking goal's and where the binders of the
//! scope it was found in still stand under the numbers they were entered
//! under (`scope_begins_with`), one lookup: a binder that leaves the
//! scope, or is entered again, takes every binder after it. A fact of
//! one token holds of any token held, and a fact of two where they were
//! in hand together, which the uses before the later binding decide
//! (`luminus_checker_theories`, `token_facts.rs`), the same wherever both
//! stand. A local written is a new local, which no answer kept names.
//! An answer on the path was found in the scope of the goal in work, and
//! is read with no such lookup.
//!
//! **Why an answer holds where it is read.** A condition is decided over
//! the hypotheses of its goal alone (`conditional.rs`, What a condition is
//! decided over). A proof of it, or of its negation, under some
//! hypotheses is one under more, and one made under a refinement is one
//! under every refinement made under it. So an answer is read where the
//! hypotheses of the goal that asks begin with those it was found under,
//! the refinement it was found under is in force, and its condition
//! converts with the one asked where the walk stands. A condition that
//! names a local made since its level began, as the proof of a condition
//! before it in a lemma's telescope, is not kept: that local is no
//! hypothesis, and below it the same condition names another.
//!
//! **A refuted answer answers only the question of the negation.** A
//! branch whose hypothesis contradicts those above it proves anything,
//! the condition refuted above among them, and the plain path then reads
//! the rule the condition gives. So the condition is asked again where a
//! refutation is read, and only its negation is not: the branch reads
//! the rule exactly where the plain path does.
//!
//! An undecided condition is not kept, since a branch's hypothesis may
//! decide it, and neither is one whose question stopped at a bound, which
//! is no answer. With `Shortcuts::conditions` off nothing is read, and
//! every condition is asked where it is met.
//!
//! Time: O(1) to mark a level, and to drop it O(the answers it kept). To
//! keep an answer, the walk of its condition for a local made since the
//! level began, and the hypotheses of the goal that asks. A lookup reads
//! the answers of the condition's head, and for each in force a
//! comparison of hypotheses, O(those it was found under), for one of the
//! statement a lookup of the scope, O(1), and where they hold a
//! conversion. The hypotheses of the goal that asks are read once,
//! O(its scope), where an answer of the head stands in force.
//! Space: the answers of the statement and of the levels on the path.

use std::rc::Rc;

use luminus_checker_asking::unify::ScopeEntered;
use luminus_rules::{LocalsMade, Refinement, Value};
use luminus_structures::Map;

/// The answers kept for the statement and on the path of the search, and
/// where each level on the path begins: each answer an `A`, which the
/// search names (`view.rs`, `SearchKept`).
pub(crate) struct ConditionsKept<A> {
    /// The answers of the statement, then of the levels on the path, the
    /// outermost first.
    answers: Vec<KeptCondition<A>>,
    /// Where each level on the path begins: its first answer, and the
    /// locals made before it.
    levels: Vec<(usize, LocalsMade)>,
    /// The places of the answers of each head, in order.
    // tidy(table): no answer: the places of `answers` by their head, cut back with them
    by_head: Map<Option<(usize, u32)>, Vec<usize>>,
}

/// A condition answered at a level.
pub(crate) struct KeptCondition<A> {
    /// The head of the condition, as the hypotheses are kept by head
    /// (`luminus_checker_asking`, `unify.rs`, `head_of`).
    pub(crate) head: Option<(usize, u32)>,
    pub(crate) condition: Value,
    /// The hypotheses of the goal that asked it.
    pub(crate) hypotheses: Rc<[(Value, Value)]>,
    /// The refinement in force where it was asked.
    pub(crate) refinement: Option<Refinement>,
    /// The binders of the scope where it was asked, as they were entered.
    pub(crate) scope: ScopeEntered,
    pub(crate) answer: A,
}

impl<A> Default for ConditionsKept<A> {
    fn default() -> Self {
        Self {
            answers: Vec::new(),
            levels: Vec::new(),
            by_head: Map::new(),
        }
    }
}

impl<A> ConditionsKept<A> {
    /// How many answers are kept, which an attempt comes back to
    /// (`SearchKept::mark`).
    pub(crate) fn len(&self) -> usize {
        self.answers.len()
    }

    /// The answers kept since an attempt began dropped, as it is given
    /// up.
    pub(crate) fn truncate(&mut self, len: usize) {
        for dropped in self.answers.drain(len.min(self.answers.len())..).rev() {
            if let Some(places) = self.by_head.get_mut(&dropped.head) {
                places.pop();
            }
        }
    }

    /// A level begins, the locals made so far before it: where its
    /// answers begin.
    pub(crate) fn begin(&mut self, locals: LocalsMade) -> usize {
        let begins = self.answers.len();
        self.levels.push((begins, locals));
        begins
    }

    /// The level that began at `begins` ends: its answers are dropped,
    /// but those of the outermost, which the statement keeps.
    pub(crate) fn end(&mut self, begins: usize) {
        self.levels.pop();
        if !self.levels.is_empty() {
            self.truncate(begins);
        }
    }

    /// A statement starts: nothing of the one before is kept.
    pub(crate) fn statement_starts(&mut self) {
        self.answers.clear();
        self.by_head.clear();
    }

    /// The locals made before the innermost level began, none outside
    /// every level.
    pub(crate) fn level_begins_after(&self) -> Option<LocalsMade> {
        self.levels.last().map(|&(_, locals)| locals)
    }

    /// An answer kept at the innermost level.
    pub(crate) fn keep(&mut self, kept: KeptCondition<A>) {
        self.by_head
            .entry(kept.head)
            .or_default()
            .push(self.answers.len());
        self.answers.push(kept);
    }

    /// The answers of the head `head`, the innermost first, each with its
    /// place. O(1) for each.
    pub(crate) fn of_head(
        &self,
        head: Option<(usize, u32)>,
    ) -> impl Iterator<Item = (usize, &KeptCondition<A>)> {
        self.by_head
            .get(&head)
            .into_iter()
            .flatten()
            .rev()
            .map(|&place| (place, &self.answers[place]))
    }

    /// The answer at `place`.
    pub(crate) fn at(&self, place: usize) -> &KeptCondition<A> {
        &self.answers[place]
    }

    /// Whether the answer at `place` was kept by a goal of the statement
    /// asked before the one in work, and not on its path.
    pub(crate) fn of_the_statement(&self, place: usize) -> bool {
        self.levels
            .first()
            .is_none_or(|&(begins, _)| place < begins)
    }
}
