//! The rules of computation with a condition, read by the two decided
//! procedures (`language/theory.md`, Rules of computation;
//! `language/proofs.md`, Contents). Conversion never reads them.
//!
//! **The steps.** One worklist over the values a procedure reads: the
//! atoms of the arithmetic's reading, and the sides of the closure's
//! equations. Each value is read through bindings, visited once, and its
//! arguments are visited after it. At a call whose head has rules with a
//! condition, the kernel's tree proposes each rule whose left side the
//! call may be, with the values of the binders the left side names
//! (`Check::conditional_matches`). The lemma's telescope is then walked.
//! Each condition is its goal at the values before it, asked of the
//! driver as a part of the goal (`Goal::part`), under its hypotheses,
//! those a branch of cases learned among them:
//! - Proved: its proof is the argument.
//! - Its negation proved: the rule does not hold here.
//! - Neither: the condition is undecided, and the failure names it, so
//!   that cases splits on its decision (`cases.rs`).
//!
//! The call is compared with the left side the lemma states at those
//! values, by conversion, and the instance is a hypothesis: the lemma
//! applied, of the type `Computes(lhs, rhs)`. Where the call as the goal
//! reads it is another value, a `.Reflexivity` between the two bridges
//! them for the closure. The right side is visited in turn.
//!
//! **Why no order is asked.** An instance is an equation added to a
//! congruence closure or to a set of facts, not an orientation of a
//! rewrite. The answer does not depend on the order instances are added
//! in, so a conditional rule needs no critical pair and no proof that it
//! ends. This is how an SMT solver instantiates a quantifier by its
//! trigger (de Moura and Bjørner, "Efficient E-matching for SMT
//! Solvers", CADE 2007; Dafny's `Seq#Index(Seq#Update(s, i, v), n)` in
//! `DafnyPrelude.bpl`), with the condition decided after the match. Lean
//! 4's `simp` discharges the side goal of a conditional lemma and drops
//! the lemma where that fails (`Simp/Rewrite.lean`, `synthesizeArgs`).
//! Here a condition neither proved nor refuted is split on instead.
//!
//! **What the kernel is shown.** The instance is a call of the lemma at
//! the values found and at the proofs of its conditions, a hypothesis of
//! the `decided` term or a step of the closure's proof; the proof of each
//! condition is a step before it that names it. The kernel types
//! it as any call: it reads no conditional rule and calls no decider.
//!
//! **The bound.** Each instance spends one question of the goal's budget
//! (`elaboration.rs`, `Searching`). A set of rules whose instances do not
//! end reaches it, and the goal is LUS9002: nothing is accepted because
//! the budget ran out.
//!
//! Not read yet: a value equal to a call only by a hypothesis. Matching
//! it there is matching modulo the classes of the closure, E-matching.
//!
//! Time: O(1) for each value whose head has no rule with a condition.
//! Otherwise one walk of the head's tree, one conversion for each
//! candidate, and one quiet question for each condition. Space: the
//! values visited.

use std::collections::HashSet;

use luminus_kernel::{Budget, ProofPart, ProofStep, Shape, Value};
use luminus_terms::Unknown;

use crate::deciders::{Answer, Goal};
use crate::elaboration::{Ck, Elab};
use crate::roles::Role;

/// What the rules with a condition gave of some values.
#[derive(Default)]
pub(crate) struct Steps {
    /// The hypotheses: each a proof and its type.
    pub(crate) made: Vec<(Value<Unknown>, Value<Unknown>)>,
    /// The conditions neither proved nor refuted, each a goal.
    pub(crate) undecided: Vec<Value<Unknown>>,
    /// The proofs of the conditions, each a step that names it, which
    /// the proofs among `made` mention: they stand before the proof of
    /// the goal (`Proof::placed`).
    pub(crate) proof: Vec<ProofStep>,
    /// The budget the instances spent, where they did.
    pub(crate) stopped: Option<Budget>,
}

/// The values visited by the steps of one goal, kept across the
/// readings of its procedure, so that each is visited once.
pub(crate) type Visited = HashSet<Value<Unknown>>;

/// The instances of the rules with a condition at the values and at what
/// they hold, and at the right side of each instance in turn.
pub(crate) fn steps(
    check: &mut Ck<'_>,
    goal: &Goal<'_>,
    roots: &[Value<Unknown>],
    visited: &mut Visited,
) -> Elab<Steps> {
    let mut steps = Steps::default();
    let mut work: Vec<Value<Unknown>> = roots.iter().rev().copied().collect();
    while let Some(value) = work.pop() {
        let value = check.read_through(value)?;
        if !visited.insert(value) {
            continue;
        }
        let matches = check.conditional_matches(value)?;
        if matches.is_empty() || asked_under(check, value)? {
            continue;
        }
        for matched in matches {
            if !spent(check) {
                steps.stopped = Some(Budget::Splits);
                return Ok(steps);
            }
            check.run_mut().conditions_asked.push(value);
            let made = instance(check, goal, &matched, value, &mut steps.proof);
            check.run_mut().conditions_asked.pop();
            match made? {
                Instance::Made { made, right } => {
                    steps.made.extend(made);
                    work.push(right);
                }
                Instance::Undecided(goal) => steps.undecided.push(goal),
                Instance::None => {}
            }
        }
        let arguments = match check.shape(value)?.0 {
            Shape::Rigid(_, Some(arguments)) => Some(arguments),
            Shape::Neutral(neutral) => {
                crate::equality::called(check, neutral).map(|(_, _, arguments)| arguments)
            }
            _ => None,
        };
        if let Some(arguments) = arguments {
            for position in (0..arguments.count()).rev() {
                work.push(check.argument_at(arguments, position)?);
            }
        }
    }
    Ok(steps)
}

/// What one rule gave at one call.
enum Instance {
    /// The hypotheses, and the right side to visit.
    Made {
        made: Vec<(Value<Unknown>, Value<Unknown>)>,
        right: Value<Unknown>,
    },
    /// A condition neither proved nor refuted.
    Undecided(Value<Unknown>),
    /// The rule does not hold here.
    None,
}

/// A rule at a call: its conditions decided, the lemma applied, and the
/// call compared with its left side.
fn instance<'s>(
    check: &mut Ck<'s>,
    goal: &Goal<'_>,
    matched: &luminus_kernel::Matched<'s, Unknown>,
    call: Value<Unknown>,
    proof: &mut Vec<ProofStep>,
) -> Elab<Instance> {
    let (block, member) = matched.rule.lemma();
    let target = check.run_mut().import(block, member);
    // One mention of the lemma: the goals of its conditions and the
    // call are read at its levels.
    let (lemma, type_) = check.member_applied(target, &[])?;
    let mut telescope = check.telescope(type_)?;
    let mut arguments = Vec::with_capacity(matched.values.len());
    for value in &matched.values {
        let argument = match value {
            Some(value) => *value,
            None => {
                let condition = check.parameter(&telescope)?;
                match decided(check, goal, condition, proof)? {
                    Some(Some(proved)) => proved,
                    Some(None) => return Ok(Instance::Undecided(condition)),
                    None => return Ok(Instance::None),
                }
            }
        };
        check.give(&mut telescope, argument)?;
        arguments.push(argument);
    }
    let stated = check.result(&telescope)?;
    let lemma = check.value_applied(lemma, &arguments)?;
    let Some([of, left, right]) = check.equal_sides(stated)? else {
        return Ok(Instance::None);
    };
    if !check.converts_as_it_stands(call, left)? {
        return Ok(Instance::None);
    }
    let mut made = Vec::with_capacity(2);
    // The call as the procedure reads it is the left side the lemma
    // states: an equation by conversion, for the closure.
    if call != left
        && let Some(same) = crate::contents::reflexive(check, of, call, left)?
    {
        made.push(same);
    }
    made.push((lemma, stated));
    Ok(Instance::Made { made, right })
}

/// A condition asked as a part of the goal, under its hypotheses, those a
/// branch of cases learned among them: a local that names its proof,
/// a step of `proof`, where it holds; none inside where neither it nor
/// its negation is proved; none where its negation is.
fn decided(
    check: &mut Ck<'_>,
    goal: &Goal<'_>,
    condition: Value<Unknown>,
    proof: &mut Vec<ProofStep>,
) -> Elab<Option<Option<Value<Unknown>>>> {
    if let Answer::Proved(proved) = goal.part(check, condition, &[])? {
        let value = proved.placed(proof);
        let named = check.proof_binder(condition);
        proof.push(ProofStep {
            type_: ProofPart::Value(condition),
            value,
            names: Some(named),
        });
        return Ok(Some(Some(Value::Local(named))));
    }
    let Some(negation) = crate::contents::library_value(check, Role::Not, &[condition])? else {
        return Ok(Some(None));
    };
    Ok(match goal.part(check, negation, &[])? {
        Answer::Proved(_) => None,
        _ => Some(None),
    })
}

/// Whether the conditions of the rules at a call are being decided
/// already, further out: the same call read again through a hypothesis.
/// O(the calls being decided), each a conversion.
fn asked_under(check: &mut Ck<'_>, call: Value<Unknown>) -> Elab<bool> {
    let asked = check.run().conditions_asked.clone();
    for before in asked {
        if before == call || check.converts_as_it_stands(before, call)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// One question of the goal's budget spent: whether one was left. A step
/// asked outside any goal spends nothing.
fn spent(check: &mut Ck<'_>) -> bool {
    match &mut check.run_mut().searching {
        Some(searching) if searching.splits > 0 => {
            searching.splits -= 1;
            true
        }
        Some(_) => false,
        None => true,
    }
}
