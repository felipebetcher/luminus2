//! A disjunction (`language/proofs.md`, Decided holes, Disjunction): a
//! goal of an erased `type` of two constructors or more, each with
//! fields and each field a proposition or a disjunction, as `Or` and
//! `Lexicographic`,
//! which the driver asks where no decider has its head and it is not of
//! one constructor (`deciders.rs`).
//!
//! **Each case alone** first, in order: where the hypotheses prove each
//! field of a case, each a part of the goal (`Goal::part`), the goal is
//! that constructor.
//!
//! **Every case negated together.** Otherwise the cases that have a
//! decision are taken in order, and the one that has none, at most one,
//! last: the term is the `match` on the decision of the first case,
//! `.Yes(p)` that case at `p`, `.No(n)` the rest decided with `n` among
//! the hypotheses, down to the last case, whose fields are decided with
//! the refutation of every case before it. So the hypotheses with every
//! case negated are refuted once, in the last case, and a disjunction
//! of k cases costs k searches, not a product: Lean's `omega` refutes the
//! conjunction of the negated cases so. A case's decision is its head's
//! (`luminus_checker`, `decide.rs`), the decision `decide(P)` reads; a case of several
//! fields has none. The `match` on a decision that is no variable is
//! written as a function of it, applied to it.
//!
//! **The constructor at its fields.** A field's type may read the fields
//! before it, so each is a new variable of its type while the next is
//! read, and the constructor is a function of them, a step under its
//! function type, applied to their proofs.
//!
//! Time: a part of the goal for each field of each case alone, then one
//! for each field of the last case. Space: the proof.

use luminus_diagnostics::{Code, Message};
use luminus_rules::Nesting;
use luminus_rules::{Local, ProofCase, ProofPart, ProofStep, Value};

use crate::deciders::{Answer, Failure, Goal, Proof};
use crate::layer::Searching;
use luminus_checker_state::checker::Stopping;

/// A case of the disjunction: its number, and its fields, each a new
/// variable and its type.
struct Case {
    number: usize,
    fields: Vec<(Local, Value)>,
}

/// The decision of a case, a value and its type.
type Decision = (Value, Value);

/// The decider of a disjunction.
pub(crate) fn disjunction(check: &mut Searching<'_>, goal: &Goal<'_>) -> Stopping<Answer> {
    let type_ = goal.type_();
    let Some(cases) = cases(check, type_)? else {
        return Ok(Answer::NotMine);
    };
    // Each case alone.
    let mut waits = None;
    for case in &cases {
        match fields_proved(check, goal, type_, case, &[])? {
            Ok(proof) => return Ok(Answer::Proved(proof)),
            Err(Answer::Waits(on)) => waits = waits.or(Some(on)),
            Err(_) => {}
        }
    }
    if let Some(on) = waits {
        return Ok(Answer::Waits(on));
    }
    // Every case negated together: those with a decision first.
    let mut decided = Vec::new();
    let mut last = None;
    for case in &cases {
        let decision = match &case.fields[..] {
            [(_, field)] => crate::decisions::decision_value(check, goal.at(), *field)?,
            _ => None,
        };
        match decision {
            Some(decision) => decided.push((case, decision)),
            None if last.is_none() => last = Some(case),
            None => return Ok(neither()),
        }
    }
    let last = match last {
        Some(last) => last,
        None => match decided.pop() {
            Some((case, _)) => case,
            None => return Ok(Answer::NotMine),
        },
    };
    Ok(
        match chain(check, goal, type_, &decided, last, Vec::new())? {
            Ok(proof) => Answer::Proved(proof),
            Err(Answer::Fails(Failure::Stopped(budget))) => Answer::Fails(Failure::Stopped(budget)),
            Err(Answer::Waits(on)) => Answer::Waits(on),
            Err(_) => neither(),
        },
    )
}

/// LUS3001: no case holds, and the cases negated together do not
/// contradict the hypotheses.
fn neither() -> Answer {
    Answer::Fails(Failure::refuted(
        Code::ArithmeticHoleFails,
        "proofs.md#decided-arithmetic",
        Message::new(
            "the goal does not follow from the hypotheses in scope: no case of it does, nor do the hypotheses refute every case together",
        ),
    ))
}

/// The cases of a goal that is a disjunction: an erased `type` of two
/// constructors or more, each with fields and each field a proposition
/// or a disjunction. None for
/// any other goal.
fn cases(check: &mut Searching<'_>, type_: Value) -> Stopping<Option<Vec<Case>>> {
    // A goal is erased: a type of which a value runs is data.
    if check.class_of(type_)?.in_program != luminus_rules::Answer::No {
        return Ok(None);
    }
    let Some((mentioned, _)) = luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        type_,
    )?
    else {
        return Ok(None);
    };
    let Some(block) = mentioned.block else {
        return Ok(None);
    };
    let count = match check.state.constructors(Some(block), mentioned.member) {
        Some(constructors) if constructors.len() >= 2 => constructors.len(),
        _ => return Ok(None),
    };
    let mut found = Vec::with_capacity(count);
    for number in 0..count {
        let mut fields: Vec<(Local, Value)> = Vec::new();
        loop {
            let given: Vec<Value> = fields
                .iter()
                .map(|&(local, _)| Value::Local(local))
                .collect();
            let Some(at) =
                luminus_checker_asking::unify::constructor_fields(check, type_, number, &given)?
            else {
                return Ok(None);
            };
            let Some(&field) = at.fields.get(fields.len()) else {
                break;
            };
            // A field is a goal: a proposition, or a disjunction.
            if !check.is_proposition(field)? && check.nested(|check| cases(check, field))?.is_none()
            {
                return Ok(None);
            }
            fields.push((check.proof_binder(field), field));
        }
        // A constructor that holds nothing is a value, not a case.
        if fields.is_empty() {
            return Ok(None);
        }
        found.push(Case { number, fields });
    }
    Ok(Some(found))
}

/// The constructor of a case at its fields, each a part of the goal
/// under the hypotheses and `more`: the proof, or what a field answered.
fn fields_proved(
    check: &mut Searching<'_>,
    goal: &Goal<'_>,
    type_: Value,
    case: &Case,
    more: &[(Value, Value)],
) -> Stopping<Result<Proof, Answer>> {
    use luminus_checker_state::checker::Tried;
    let built = luminus_checker_state::checker::attempt(check, |check| {
        Ok(
            match (|| {
                let mut steps = Vec::new();
                let mut proofs = Vec::with_capacity(case.fields.len());
                for &(_, field) in &case.fields {
                    match goal.part(check, field, more)? {
                        Answer::Proved(proof) => proofs.push(proof.placed(&mut steps)),
                        other => return Ok(Err(other)),
                    }
                }
                let given: Vec<Value> = case
                    .fields
                    .iter()
                    .map(|&(local, _)| Value::Local(local))
                    .collect();
                let Some(value) = luminus_checker_asking::unify::constructor_fields(
                    check,
                    type_,
                    case.number,
                    &given,
                )?
                .and_then(|at| at.value) else {
                    return Ok(Err(Answer::NotMine));
                };
                let binders: Vec<luminus_rules::PartBinder> = case
                    .fields
                    .iter()
                    .map(|&(local, field)| (local, ProofPart::Value(field), None))
                    .collect();
                steps.push(ProofStep {
                    type_: ProofPart::FunctionType {
                        binders: binders.clone(),
                        result: Box::new(ProofPart::Value(type_)),
                    },
                    value: ProofPart::Function {
                        kind: luminus_rules::terms::Kind::Erased,
                        binders,
                        body: Box::new(ProofPart::Value(value)),
                    },
                    names: None,
                });
                let result = ProofPart::Apply(Box::new(ProofPart::Step(steps.len() - 1)), proofs);
                Ok::<_, luminus_checker_state::checker::Stop>(Ok(Proof { steps, result }))
            })()? {
                Ok(proof) => Tried::Kept(proof),
                Err(answer) => Tried::GivenUp(answer.unproved(check)),
            },
        )
    })?;
    Ok(match built {
        Tried::Kept(proof) => Ok(proof),
        Tried::GivenUp(unproved) => Err(unproved.into()),
    })
}

/// The `match` on the decision of the first case of `decided`: its
/// `.Yes` that case, its `.No` the rest with the refutation among the
/// hypotheses, and the last case where none is left.
fn chain(
    check: &mut Searching<'_>,
    goal: &Goal<'_>,
    type_: Value,
    decided: &[(&Case, Decision)],
    last: &Case,
    more: Vec<(Value, Value)>,
) -> Stopping<Result<Proof, Answer>> {
    let Some(((case, (decision, decision_type)), rest)) = decided.split_first() else {
        return fields_proved(check, goal, type_, last, &more);
    };
    let variable = check.proof_binder(*decision_type);
    let environment = check.writer().environment_now();
    let mut branches = Vec::with_capacity(2);
    for number in 0..2u32 {
        let asked = (*decision_type, Value::Local(variable), number, environment);
        let Some(probed) = luminus_rules::Typing::probing(check, asked, |check, probe| {
            let bound = match crate::cases::case_bound(check, probe)? {
                Some(bound) if bound.fields.len() == 1 && bound.hypotheses.is_empty() => bound,
                _ => return Ok(None),
            };
            let field = bound.fields[0];
            let branch = match number {
                // `.Yes(p)`: the case at `p`.
                0 => luminus_checker_asking::unify::constructor_fields(
                    check,
                    type_,
                    case.number,
                    &[Value::Local(field)],
                )
                .map(|at| {
                    at.and_then(|at| at.value)
                        .map(Proof::value)
                        .ok_or(Answer::NotMine)
                })
                .map_err(Into::into),
                // `.No(n)`: the rest, with `n`.
                _ => {
                    let mut more = more.clone();
                    more.push((Value::Local(field), check.local_type(field)));
                    check.nested(|check| chain(check, goal, type_, rest, last, more))
                }
            };
            // A failure says the case as the probe refined it.
            let branch = match branch {
                Ok(Err(answer)) => Ok(Err(answer.said_here(check))),
                other => other,
            };
            Ok::<_, luminus_checker_state::checker::Stop>(Some((bound, branch)))
        })?
        else {
            continue;
        };
        let Some((bound, branch)) = probed? else {
            return Ok(Err(Answer::NotMine));
        };
        match branch? {
            Ok(proof) => branches.push(ProofCase {
                number,
                fields: bound.fields,
                hypotheses: bound.hypotheses,
                steps: proof.steps,
                result: proof.result,
            }),
            Err(answer) => return Ok(Err(answer)),
        }
    }
    let cases = ProofPart::Cases {
        scrutinee: variable,
        motive: Box::new(ProofPart::Value(goal.type_())),
        branches,
        over: None,
    };
    let binders = vec![(variable, ProofPart::Value(*decision_type), None)];
    Ok(Ok(Proof {
        steps: vec![ProofStep {
            type_: ProofPart::FunctionType {
                binders: binders.clone(),
                result: Box::new(ProofPart::Value(goal.type_())),
            },
            value: ProofPart::Function {
                kind: luminus_rules::terms::Kind::Erased,
                binders,
                body: Box::new(cases),
            },
            names: None,
        }],
        result: ProofPart::Apply(
            Box::new(ProofPart::Step(0)),
            vec![ProofPart::Value(*decision)],
        ),
    }))
}
