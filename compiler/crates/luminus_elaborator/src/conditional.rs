//! The rules of computation with a condition, read by the two decided
//! procedures (`language/theory.md`, Rules of computation;
//! `language/proofs.md`, Contents). Conversion never reads them.
//!
//! **The steps.** One worklist over the values a procedure reads: the
//! atoms of the arithmetic's reading, and the sides of the closure's
//! equations. Each value is read through bindings, visited once, and its
//! arguments are visited after it, and so is the call it computes to as
//! the closure reads it (`equality.rs`, `computed`), so that a rule with
//! a condition is matched at what a rule with none stepped it to. At a call whose head has rules with a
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
//! **Matched in place.** An instance's right side is read in the place
//! of its call inside each call that holds it, which is then visited:
//! `drop(1, drop(i, update(c, i, v)))`, whose inner call a rule steps to
//! `update(drop(i, c), 0, v)`, is read as `drop(1, update(drop(i, c), 0,
//! v))`, where a rule on `drop` of an `update` is matched. The closure
//! makes the two one by congruence. This is matching up to the instances
//! found, the part of E-matching that rewriting under a context needs
//! (Lean's `simp` rewrites at every position; de Moura and Bjørner's
//! E-matching matches modulo the classes).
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
//! **Rules of a goal.** A lemma to `Gives(G)` is a rule of the goal `G`
//! (`language/theory.md`, Rules of a goal), in the same tree of its head.
//! The driver of goals asks it of a goal its head's decider did not prove
//! (`by_rules`): the goal is matched by the tree, the lemma's telescope
//! walked as above (`applied`), and the goal compared with what the lemma
//! states at those values; the proof is the lemma applied, after the
//! steps that prove its conditions. A goal asked again while the
//! conditions of a rule on it are asked is not read again. The steps of
//! the two procedures skip such a rule: it reads no value.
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

use luminus_kernel::{Budget, ProofPart, ProofStep, Shape, Value};

use crate::deciders::{Answer, Goal, Proof};
use crate::elaboration::{Elab, Elaborator};
use crate::roles::Role;
use luminus_structures::{Map, Set};

/// What the rules with a condition gave of some values.
#[derive(Default)]
pub(crate) struct Steps {
    /// The hypotheses: each a proof and its type.
    pub(crate) made: Vec<(Value, Value)>,
    /// The conditions neither proved nor refuted, each a goal.
    pub(crate) undecided: Vec<Value>,
    /// The proofs of the conditions, each a step that names it, which
    /// the proofs among `made` mention: they stand before the proof of
    /// the goal (`Proof::placed`).
    pub(crate) proof: Vec<ProofStep>,
    /// The budget the instances spent, where they did.
    pub(crate) stopped: Option<Budget>,
}

/// The values visited by the steps of one goal, kept across the
/// readings of its procedure, so that each is visited once.
pub(crate) type Visited = Set<Value>;

/// The instances of the rules with a condition at the values and at what
/// they hold, and at the right side of each instance in turn.
pub(crate) fn steps(
    check: &mut Elaborator<'_>,
    goal: &Goal<'_>,
    roots: &[Value],
    visited: &mut Visited,
) -> Elab<Steps> {
    let mut steps = Steps::default();
    let mut work: Vec<Value> = roots.iter().rev().copied().collect();
    // The calls each value visited is an argument of, at its place: an
    // instance's right side is read in the place of its call there too.
    let mut holders: Map<Value, Vec<(Value, u32)>> = Map::default();
    while let Some(value) = work.pop() {
        let value = check.read_through(value)?;
        if !visited.insert(value) {
            continue;
        }
        // The call it computes to, as the closure reads it, where a rule
        // with no condition steps it to another: `content_at(drop(k, c),
        // i)` is `content_at(c, k + i)`, where a rule on `c` is matched.
        let read = crate::equality::computed(check, value)?;
        if read != value {
            work.push(read);
            read_in_place(check, &mut holders, &mut work, value, read)?;
        }
        if let Some((_, arguments)) = check.application(value)? {
            for (position, argument) in arguments.into_iter().enumerate() {
                let argument = check.read_through(argument)?;
                holders
                    .entry(argument)
                    .or_default()
                    .push((value, position as u32));
            }
        }
        let matches = check.conditional_matches(value)?;
        // A call whose rules are being decided further out is read there,
        // its arguments with it.
        if !matches.is_empty() && asked_under(check, value)? {
            continue;
        }
        if matches.is_empty() {
            push_arguments(check, value, &mut work)?;
            continue;
        }
        for matched in matches {
            // A rule of a goal proves a goal, and reads no value.
            if matched.rule.of_a_goal() {
                continue;
            }
            if !spent(check, goal)? {
                steps.stopped = Some(Budget::Splits);
                return Ok(steps);
            }
            check.elaboration.conditions_asked.push(value);
            let made = instance(check, goal, &matched, value, &mut steps.proof);
            check.elaboration.conditions_asked.pop();
            match made? {
                Instance::Made { made, right } => {
                    steps.made.extend(made);
                    work.push(right);
                    let right = check.read_through(right)?;
                    read_in_place(check, &mut holders, &mut work, value, right)?;
                }
                Instance::Undecided(goal) => steps.undecided.push(goal),
                Instance::None => {}
            }
        }
        push_arguments(check, value, &mut work)?;
    }
    Ok(steps)
}

/// A value read as another, `right`, by a rule: each call that holds the
/// value holds `right` there too, by congruence, and is read so, visited
/// in turn and held where the call is. O(the calls that hold the value).
fn read_in_place(
    check: &mut Elaborator<'_>,
    holders: &mut Map<Value, Vec<(Value, u32)>>,
    work: &mut Vec<Value>,
    value: Value,
    right: Value,
) -> Elab<()> {
    let Some(held) = holders.get(&value).cloned() else {
        return Ok(());
    };
    holders
        .entry(right)
        .or_default()
        .extend(held.iter().copied());
    for (holder, position) in held {
        let path = [luminus_kernel::Step::Argument(position)];
        let rewritten = check.replaced(holder, &path, right)?;
        if let Some(held) = holders.get(&holder).cloned() {
            holders.entry(rewritten).or_default().extend(held);
        }
        work.push(rewritten);
    }
    Ok(())
}

/// The arguments of a call, to visit after it.
fn push_arguments(check: &mut Elaborator<'_>, value: Value, work: &mut Vec<Value>) -> Elab<()> {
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
    Ok(())
}

/// What one rule gave at one call.
enum Instance {
    /// The hypotheses, and the right side to visit.
    Made {
        made: Vec<(Value, Value)>,
        right: Value,
    },
    /// A condition neither proved nor refuted.
    Undecided(Value),
    /// The rule does not hold here.
    None,
}

/// A rule at a call: its conditions decided, the lemma applied, and the
/// call compared with its left side.
fn instance<'s>(
    check: &mut Elaborator<'s>,
    goal: &Goal<'_>,
    matched: &luminus_kernel::Matched<'s>,
    call: Value,
    proof: &mut Vec<ProofStep>,
) -> Elab<Instance> {
    let (lemma, stated) = match applied(check, goal, matched, proof)? {
        Applied::Lemma(lemma, stated) => (lemma, stated),
        Applied::Undecided(condition) => return Ok(Instance::Undecided(condition)),
        Applied::None => return Ok(Instance::None),
    };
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

/// The lemma of a rule at the values matched and at the proofs of its
/// conditions, each a part of the goal.
pub(crate) enum Applied {
    /// The lemma applied, and the type it states there.
    Lemma(Value, Value),
    /// A condition neither proved nor refuted.
    Undecided(Value),
    /// A condition is refuted: the rule does not hold here.
    None,
}

/// The lemma of a rule applied: its telescope walked, each binder the
/// left side names given its value, each condition asked as a part of
/// the goal, its proof a step of `proof`. One mention of the lemma, so
/// the goals of its conditions are read at its levels.
pub(crate) fn applied<'s>(
    check: &mut Elaborator<'s>,
    goal: &Goal<'_>,
    matched: &luminus_kernel::Matched<'s>,
    proof: &mut Vec<ProofStep>,
) -> Elab<Applied> {
    let (block, member) = matched.rule.lemma();
    let target = check.writer_mut().import(block, member);
    let (lemma, type_) = crate::unify::applied(check, luminus_kernel::Callee::Member(target), &[])?;
    let mut telescope = check.telescope(type_)?;
    let mut arguments = Vec::with_capacity(matched.values.len());
    for value in &matched.values {
        let argument = match value {
            Some(value) => *value,
            None => {
                let condition = check.parameter(&telescope)?;
                match decided(check, goal, condition, proof)? {
                    Some(Some(proved)) => proved,
                    Some(None) => return Ok(Applied::Undecided(condition)),
                    None => return Ok(Applied::None),
                }
            }
        };
        // The tree proposes a value for each binder the left side names,
        // one occurrence of it read: where the binder stands twice, as `T`
        // in `Valid(T, to_bytes(item))`, the value read at one may not be
        // of the type the other gives it, and then the rule does not match.
        match crate::unify::give_fitted(check, &mut telescope, argument) {
            Ok(()) => {}
            Err(
                luminus_kernel::Refusal::Wrong(luminus_kernel::Wrong::Unfitted)
                | luminus_kernel::Refusal::Differs(luminus_kernel::Wrong::Unfitted, _),
            ) => return Ok(Applied::None),
            Err(refusal) => return Err(refusal.into()),
        }
        arguments.push(argument);
    }
    let stated = check.result(&telescope)?;
    let lemma = crate::unify::applied(check, luminus_kernel::Callee::Value(lemma), &arguments)?.0;
    Ok(Applied::Lemma(lemma, stated))
}

/// A goal proved by a rule the library states of its head
/// (`language/theory.md`, Rules of a goal): each rule whose goal the
/// goal may be, its conditions parts of the goal, the goal compared with
/// what the lemma states at those values. The proof, or the conditions
/// neither proved nor refuted, which cases splits on. A goal asked again
/// while the conditions of a rule on it are asked is not read again.
pub(crate) fn by_rules(
    check: &mut Elaborator<'_>,
    goal: &Goal<'_>,
) -> Elab<Result<Proof, Vec<Value>>> {
    let value = goal.type_();
    let matches = check.conditional_matches(value)?;
    let mut undecided = Vec::new();
    if matches.iter().all(|matched| !matched.rule.of_a_goal()) || asked_under(check, value)? {
        return Ok(Err(undecided));
    }
    for matched in matches {
        if !matched.rule.of_a_goal() {
            continue;
        }
        if !spent(check, goal)? {
            break;
        }
        let mut steps = Vec::new();
        check.elaboration.conditions_asked.push(value);
        let made = applied(check, goal, &matched, &mut steps);
        check.elaboration.conditions_asked.pop();
        match made? {
            Applied::Lemma(lemma, stated) => {
                if check.converts_as_it_stands(stated, value)? {
                    return Ok(Ok(Proof {
                        steps,
                        result: ProofPart::Value(lemma),
                    }));
                }
            }
            Applied::Undecided(condition) => undecided.push(condition),
            Applied::None => {}
        }
    }
    Ok(Err(undecided))
}

/// A condition asked as a part of the goal, under its hypotheses, those a
/// branch of cases learned among them: a local that names its proof,
/// a step of `proof`, where it holds; none inside where neither it nor
/// its negation is proved; none where its negation is.
fn decided(
    check: &mut Elaborator<'_>,
    goal: &Goal<'_>,
    condition: Value,
    proof: &mut Vec<ProofStep>,
) -> Elab<Option<Option<Value>>> {
    if let Ok(named) = goal.named_part(check, condition, &[], proof)? {
        return Ok(Some(Some(named)));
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
fn asked_under(check: &mut Elaborator<'_>, call: Value) -> Elab<bool> {
    let asked = check.elaboration.conditions_asked.clone();
    for before in asked {
        if before == call || check.converts_as_it_stands(before, call)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// One question of the budget of cases of the question in work spent:
/// whether one was left (`deciders::budget`).
fn spent(check: &mut Elaborator<'_>, goal: &Goal<'_>) -> Elab<bool> {
    Ok(crate::deciders::budget(check, goal)?.split())
}
