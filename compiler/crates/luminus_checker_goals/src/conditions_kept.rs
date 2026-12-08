//! The answers of the conditions of rules (`luminus_checker_theories`,
//! `conditional.rs`, `decided`) kept at the level of the search that
//! found them, and read by every part and branch below it.
//!
//! **A level** is the extent of one goal the driver asks (`driver.rs`,
//! `proved`): `level` marks where its answers begin and drops them on
//! every path out. A branch of a proof by cases and a part of a goal are
//! asked of `proved` again inside the level of their goal, so they read
//! its answers, and a sibling's answers are gone before it is asked. An
//! attempt given up drops what it kept (`SearchKept::mark`). z3
//! keeps an instance of a quantifier for the scope it was made at and
//! every scope below it in the same way (`src/smt/qi_queue.cpp`,
//! `push_scope`, `pop_scope`).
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
//! Time: O(1) to mark a level and to drop it. To keep an answer, the
//! walk of its condition for a local made since the level began, and the
//! hypotheses of the goal that asks. A lookup reads the answers of the
//! condition's head on the path, each a comparison of hypotheses and,
//! where they hold, a conversion; the hypotheses of the goal that asks
//! are read once, where an answer of the head stands in force.
//! Space: the answers of the levels on the path.

use std::rc::Rc;

use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Stopping;
use luminus_rules::{ConversionReads, HoldsConverting};
use luminus_rules::{LocalsMade, Refinement, Value};

use crate::answer::Proof;
use crate::goal::Goal;
use crate::view::Searching;

/// What a condition was found to be.
#[derive(Clone)]
pub enum ConditionAnswer {
    /// Proved, by this proof.
    Proved(Proof),
    /// Its negation proved: the rule does not hold there.
    Refuted,
}

/// The answers kept on the path of the search, and where each level on
/// it begins.
#[derive(Default)]
pub(crate) struct ConditionsKept {
    /// The answers of the levels on the path, the outermost first.
    answers: Vec<KeptCondition>,
    /// Where each level on the path begins: its first answer, and the
    /// locals made before it.
    levels: Vec<(usize, LocalsMade)>,
}

/// A condition answered at a level.
struct KeptCondition {
    /// The head of the condition, as the hypotheses are kept by head
    /// (`luminus_checker_asking`, `unify.rs`, `head_of`).
    head: Option<(usize, u32)>,
    condition: Value,
    /// The hypotheses of the goal that asked it.
    hypotheses: Rc<[(Value, Value)]>,
    /// The refinement in force where it was asked.
    refinement: Option<Refinement>,
    answer: ConditionAnswer,
}

impl ConditionsKept {
    /// How many answers are kept, which an attempt comes back to
    /// (`SearchKept::mark`).
    pub(crate) fn len(&self) -> usize {
        self.answers.len()
    }

    /// The answers kept since an attempt began dropped, as it is given
    /// up.
    pub(crate) fn truncate(&mut self, len: usize) {
        self.answers.truncate(len);
    }
}

/// `walk` as one level of the search: what it keeps is read by what it
/// asks, and dropped after it on every path.
pub fn level<'c, 's, R>(
    check: &mut Searching<'c, 's>,
    walk: impl FnOnce(&mut Searching<'c, 's>) -> R,
) -> R {
    let begins = check.searching.conditions.answers.len();
    let locals = check.checker.rules.locals_made();
    check.searching.conditions.levels.push((begins, locals));
    let walked = walk(check);
    let kept = &mut check.searching.conditions;
    kept.levels.pop();
    kept.answers.truncate(begins);
    walked
}

/// The answer kept above for `condition` asked of `goal`, where one
/// holds here (module top).
pub fn read(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    condition: Value,
) -> Stopping<Option<ConditionAnswer>> {
    if check.searching.conditions.answers.is_empty() {
        return Ok(None);
    }
    let head = luminus_checker_asking::unify::head_of(&mut check.asking(), condition)?;
    let mut hypotheses = None;
    for place in (0..check.searching.conditions.answers.len()).rev() {
        let kept = &check.searching.conditions.answers[place];
        if kept.head != head || !check.checker.rules.in_force(kept.refinement) {
            continue;
        }
        let (before, kept_hypotheses) = (kept.condition, kept.hypotheses.clone());
        let asking = match &hypotheses {
            Some(asking) => asking,
            None => hypotheses.insert(goal.hypotheses(check)?),
        };
        if !asking.starts_with(&kept_hypotheses) {
            continue;
        }
        if before == condition || check.asking().converts_where_it_stands(before, condition)? {
            return Ok(Some(
                check.searching.conditions.answers[place].answer.clone(),
            ));
        }
    }
    Ok(None)
}

/// Keeps the answer of `condition` asked of `goal` at the innermost
/// level, where it names no local made since that level began (module
/// top).
pub fn keep(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    condition: Value,
    answer: ConditionAnswer,
) -> Stopping<()> {
    let Some(&(_, locals)) = check.searching.conditions.levels.last() else {
        return Ok(());
    };
    if check
        .checker
        .rules
        .converting()
        .names_local_made_since(condition, locals)?
    {
        return Ok(());
    }
    let head = luminus_checker_asking::unify::head_of(&mut check.asking(), condition)?;
    let hypotheses = goal.hypotheses(check)?.into();
    let refinement = check.checker.rules.converting().refinement();
    check.searching.conditions.answers.push(KeptCondition {
        head,
        condition,
        hypotheses,
        refinement,
        answer,
    });
    Ok(())
}
