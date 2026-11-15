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
//! (`decide.rs`), the decision `decide(P)` reads; a case of several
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
use luminus_kernel::{Local, ProofCase, ProofPart, ProofStep, Shape, Value};
use luminus_terms::Unknown;

use crate::deciders::{Answer, Failure, Goal, Proof};
use crate::elaboration::{Ck, Elab};

/// A case of the disjunction: its number, and its fields, each a new
/// variable and its type.
struct Case {
    number: usize,
    fields: Vec<(Local<Unknown>, Value<Unknown>)>,
}

/// The decision of a case, a value and its type.
type Decision = (Value<Unknown>, Value<Unknown>);

/// The decider of a disjunction.
pub(crate) fn disjunction(check: &mut Ck<'_>, goal: &Goal<'_>) -> Elab<Answer> {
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
            [(_, field)] => crate::decide::decision_value(check, goal.at(), *field)?,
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
        Message::new(
            "the goal does not follow from the hypotheses in scope: no case of it does, nor do the hypotheses refute every case together",
        ),
    ))
}

/// The cases of a goal that is a disjunction: an erased `type` of two
/// constructors or more, each with fields and each field a proposition
/// or a disjunction. None for
/// any other goal.
fn cases(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<Option<Vec<Case>>> {
    // A goal is erased: a type of which a value runs is data.
    if check.class_of(type_)?.in_program != luminus_kernel::Answer::No {
        return Ok(None);
    }
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(mentioned, _), _) = check.shape(weak)? else {
        return Ok(None);
    };
    let Some(block) = mentioned.block else {
        return Ok(None);
    };
    let count = match check.run().constructors(Some(block), mentioned.member) {
        Some(constructors) if constructors.len() >= 2 => constructors.len(),
        _ => return Ok(None),
    };
    let mut found = Vec::with_capacity(count);
    for number in 0..count {
        let mut fields: Vec<(Local<Unknown>, Value<Unknown>)> = Vec::new();
        loop {
            let given: Vec<Value<Unknown>> = fields
                .iter()
                .map(|&(local, _)| Value::Local(local))
                .collect();
            let Some(at) = check.constructor_fields(type_, number, &given)? else {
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
    check: &mut Ck<'_>,
    goal: &Goal<'_>,
    type_: Value<Unknown>,
    case: &Case,
    more: &[(Value<Unknown>, Value<Unknown>)],
) -> Elab<Result<Proof, Answer>> {
    let trial = crate::elaboration::attempt(check);
    let built = (|| {
        let mut steps = Vec::new();
        let mut proofs = Vec::with_capacity(case.fields.len());
        for &(_, field) in &case.fields {
            match goal.part(check, field, more)? {
                Answer::Proved(proof) => proofs.push(placed(proof, &mut steps)),
                other => return Ok(Err(other)),
            }
        }
        let given: Vec<Value<Unknown>> = case
            .fields
            .iter()
            .map(|&(local, _)| Value::Local(local))
            .collect();
        let Some(value) = check
            .constructor_fields(type_, case.number, &given)?
            .and_then(|at| at.value)
        else {
            return Ok(Err(Answer::NotMine));
        };
        let binders: Vec<(Local<Unknown>, ProofPart)> = case
            .fields
            .iter()
            .map(|&(local, field)| (local, ProofPart::Value(field)))
            .collect();
        steps.push(ProofStep {
            type_: ProofPart::FunctionType {
                binders: binders.clone(),
                result: Box::new(ProofPart::Value(type_)),
            },
            value: ProofPart::Function {
                binders,
                body: Box::new(ProofPart::Value(value)),
            },
        });
        let result = ProofPart::Apply(Box::new(ProofPart::Step(steps.len() - 1)), proofs);
        Ok::<_, crate::elaboration::Stop>(Ok(Proof { steps, result }))
    })();
    match built {
        Ok(Ok(proof)) => {
            crate::elaboration::keep(check, trial);
            Ok(Ok(proof))
        }
        Ok(Err(answer)) => {
            crate::elaboration::give_up(check, trial);
            Ok(Err(answer))
        }
        Err(stop) => Err(crate::elaboration::stopped(check, trial, stop)),
    }
}

/// The `match` on the decision of the first case of `decided`: its
/// `.Yes` that case, its `.No` the rest with the refutation among the
/// hypotheses, and the last case where none is left.
fn chain(
    check: &mut Ck<'_>,
    goal: &Goal<'_>,
    type_: Value<Unknown>,
    decided: &[(&Case, Decision)],
    last: &Case,
    more: Vec<(Value<Unknown>, Value<Unknown>)>,
) -> Elab<Result<Proof, Answer>> {
    let Some(((case, (decision, decision_type)), rest)) = decided.split_first() else {
        return fields_proved(check, goal, type_, last, &more);
    };
    let variable = check.proof_binder(*decision_type);
    let environment = check.run().writer.environment_now();
    let mut branches = Vec::with_capacity(2);
    for number in 0..2u32 {
        let Some(probe) =
            check.probe(*decision_type, Value::Local(variable), number, environment)?
        else {
            continue;
        };
        let fields: Vec<Local<Unknown>> = probe
            .fields
            .iter()
            .filter_map(|field| match field {
                Value::Local(local) => Some(*local),
                _ => None,
            })
            .collect();
        let [field] = fields[..] else {
            check.unprobe(probe);
            return Ok(Err(Answer::NotMine));
        };
        let branch = match number {
            // `.Yes(p)`: the case at `p`.
            0 => check
                .constructor_fields(type_, case.number, &[Value::Local(field)])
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
        check.unprobe(probe);
        match branch? {
            Ok(proof) => branches.push(ProofCase {
                number,
                fields,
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
    };
    let binders = vec![(variable, ProofPart::Value(*decision_type))];
    Ok(Ok(Proof {
        steps: vec![ProofStep {
            type_: ProofPart::FunctionType {
                binders: binders.clone(),
                result: Box::new(ProofPart::Value(goal.type_())),
            },
            value: ProofPart::Function {
                binders,
                body: Box::new(cases),
            },
        }],
        result: ProofPart::Apply(
            Box::new(ProofPart::Step(0)),
            vec![ProofPart::Value(*decision)],
        ),
    }))
}

/// A proof placed among the steps of another: its steps after those
/// there, each mention of a step moved by as many, and its value.
fn placed(proof: Proof, steps: &mut Vec<ProofStep>) -> ProofPart {
    let offset = steps.len();
    for step in proof.steps {
        steps.push(ProofStep {
            type_: moved(step.type_, offset),
            value: moved(step.value, offset),
        });
    }
    moved(proof.result, offset)
}

/// A part whose mentions of steps are moved by `offset`. The steps of a
/// branch of a proof by cases are its own, and stay. O(the part).
fn moved(part: ProofPart, offset: usize) -> ProofPart {
    if offset == 0 {
        return part;
    }
    let all = |parts: Vec<ProofPart>| -> Vec<ProofPart> {
        parts.into_iter().map(|part| moved(part, offset)).collect()
    };
    let binders = |binders: Vec<(Local<Unknown>, ProofPart)>| {
        binders
            .into_iter()
            .map(|(local, type_)| (local, moved(type_, offset)))
            .collect()
    };
    let boxed = |part: Box<ProofPart>| Box::new(moved(*part, offset));
    match part {
        ProofPart::Step(place) => ProofPart::Step(place + offset),
        ProofPart::Value(_) | ProofPart::Decided(_) => part,
        ProofPart::Apply(callee, arguments) => ProofPart::Apply(boxed(callee), all(arguments)),
        ProofPart::Field(of, number) => ProofPart::Field(boxed(of), number),
        ProofPart::Function { binders: of, body } => ProofPart::Function {
            binders: binders(of),
            body: boxed(body),
        },
        ProofPart::FunctionType {
            binders: of,
            result,
        } => ProofPart::FunctionType {
            binders: binders(of),
            result: boxed(result),
        },
        ProofPart::Tuple(fields) => ProofPart::Tuple(all(fields)),
        ProofPart::TupleType { binders: of } => ProofPart::TupleType {
            binders: binders(of),
        },
        ProofPart::NoBranch { scrutinee, motive } => ProofPart::NoBranch {
            scrutinee: boxed(scrutinee),
            motive: boxed(motive),
        },
        ProofPart::Cast {
            from,
            to,
            proof,
            value,
        } => ProofPart::Cast {
            from: boxed(from),
            to: boxed(to),
            proof: boxed(proof),
            value: boxed(value),
        },
        ProofPart::Cases {
            scrutinee,
            motive,
            branches,
        } => ProofPart::Cases {
            scrutinee,
            motive: boxed(motive),
            branches,
        },
    }
}
