//! The stage that decides a judgment read off a type, `Objective`,
//! `Splits` or `Capturable` (`language/proofs.md`), one more answer where
//! an unknown of a `_` or of a binder left out is filled (`unify.rs`,
//! `settle`).
//!
//! The kernel's walk reads the type (`luminus_kernel`, `judgment.rs`) and
//! asks this stage, at each part, whether a fact of the scope holds
//! there: one of the judgment's head (or of `Objective` for
//! `Capturable`) whose type converts with the part, or one of function
//! type that ends in one, its binders new unknowns, whose result
//! converts with the part and fixes every binder. The term of the hole is
//! the `decided` term of the instances used, each the fact at the values
//! found, and no certificate: the kernel reads the type again with their
//! types as the facts. A hole whose type holds an unknown not solved yet
//! waits on it, as a hole of arithmetic does (`decided.rs`).
//!
//! The facts of the scope are kept by the head of their type (`unify.rs`,
//! `Hypotheses`), so a part is asked the facts of one judgment alone. The
//! term holds the instances used and no certificate. A part that does not
//! hold is LUS3007 for `Objective` and `Capturable`, LUS4019 for `Splits`,
//! and LUS3006 for a `depth` not below the level.
//!
//! Time: the walk, and at each part one comparison for each fact of the
//! judgment's head in scope. Space: the instances used.

use luminus_diagnostics::{Code, Message};
use luminus_kernel::{Escape, Judgment, Refusal, Value};
use luminus_terms::Unknown;

use crate::decided::{Asked, Decided};
use crate::elaboration::{Ck, Elab, Stop, blame};
use crate::names::At;
use crate::unify::Own;

use crate::unify::Fact;

/// A fact that holds: its value and its type.
type Held = (Value<Unknown>, Value<Unknown>);

/// Decides a goal of a judgment read off a type from the facts of the
/// scope where the walk stands. None where the goal is no such
/// judgment.
pub(crate) fn decided(
    check: &mut Ck<'_>,
    own: &Own,
    goal: Value<Unknown>,
    at: At,
    asked: Asked,
) -> Elab<Option<Decided>> {
    let Some((judgment, part)) = check.judgment_goal(goal)? else {
        return Ok(None);
    };
    let unknown = own.unknown();
    let mut facts: Vec<Fact> = Vec::new();
    let answering: &[Judgment] = match judgment {
        Judgment::Capturable => &[Judgment::Capturable, Judgment::Objective],
        _ => std::slice::from_ref(&judgment),
    };
    for &answering in answering {
        if let Some(head) = judgment_head(check, answering, part)? {
            facts.extend(crate::unify::facts_of_head(check, own, head)?);
        }
    }
    let mut used: Vec<Held> = Vec::new();
    let walked = {
        let mut answer = |check: &mut Ck<'_>, asked_part: Value<Unknown>| {
            for &fact in &facts {
                if let Some(instance) = instance(check, judgment, fact, asked_part)? {
                    used.push(instance);
                    return Ok(true);
                }
            }
            Ok(false)
        };
        check.judge_type(judgment, part, &mut answer)
    };
    match walked {
        Ok(None) => {
            let values: Vec<Value<Unknown>> = used.iter().map(|(value, _)| *value).collect();
            let types: Vec<Value<Unknown>> = used.iter().map(|(_, type_)| *type_).collect();
            let locals = crate::decided::read_locals(check, own, goal, &values, &types)?;
            match check.solve_decided(unknown, &values, &[], &locals) {
                Ok(Ok(())) => Ok(Some(Decided::Filled)),
                Ok(Err(Escape::Waits(on))) if asked == Asked::Waiting && on != unknown => {
                    crate::decided::wait_in_scope(check, own, at, on)?;
                    Ok(Some(Decided::NotAGoal))
                }
                Ok(Err(_)) | Err(Refusal::Stuck(_)) => Ok(Some(Decided::NotAGoal)),
                Err(refusal) => Err(blame(check, Stop::Refusal(refusal), at)),
            }
        }
        Ok(Some(failing)) => match asked {
            Asked::Quietly => Ok(Some(Decided::Fails(String::new()))),
            Asked::Waiting | Asked::Last => Err(fails(check, judgment, (part, failing), at)),
        },
        Err(Refusal::Stuck(on)) => {
            if asked == Asked::Waiting && on != unknown {
                crate::decided::wait_in_scope(check, own, at, on)?;
            }
            Ok(Some(Decided::NotAGoal))
        }
        Err(refusal) => Err(blame(check, Stop::Refusal(refusal), at)),
    }
}

/// The head a fact of a judgment is kept under: its former, read at
/// `part`, where the file reaches it.
fn judgment_head(
    check: &mut Ck<'_>,
    judgment: Judgment,
    part: Value<Unknown>,
) -> Elab<Option<(usize, u32)>> {
    let name = match judgment {
        Judgment::Objective => crate::library::Name::Objective,
        Judgment::Splits => crate::library::Name::Splits,
        Judgment::Capturable => crate::library::Name::Capturable,
        // No goal: what decided arithmetic reads of `depth`.
        Judgment::Depth => return Ok(None),
    };
    let run = check.run_mut();
    let Some((block, member)) = run.library_member(name, None) else {
        return Ok(None);
    };
    let target = run.import(block, member);
    let asked = check.member_at(target, &[part])?;
    crate::unify::head_of(check, asked)
}

/// The instance of a fact that holds at a part, with its type: the fact
/// itself where its type converts with `J(part)`, or a fact of function
/// type at new unknowns that its result, compared with the part, fixes.
/// None where it does not hold there.
fn instance(
    check: &mut Ck<'_>,
    judgment: Judgment,
    (value, type_, over): Fact,
    part: Value<Unknown>,
) -> Result<Option<Held>, Refusal<Unknown>> {
    if !over {
        let Some((fact, of)) = check.judgment_goal(type_)? else {
            return Ok(None);
        };
        return Ok(
            (judgment.answered_by(fact) && check.converts_as_it_stands(of, part)?)
                .then_some((value, type_)),
        );
    }
    let trial = crate::elaboration::attempt(check);
    let found = (|| {
        let mut telescope = check.telescope(type_)?;
        let mut holes = Vec::new();
        while telescope.given() < telescope.count() {
            let binder = check.parameter(&telescope)?;
            let (hole, typed) = check.hole_of(binder)?;
            let hole_value = check.value(&typed)?;
            check.give(&mut telescope, hole_value)?;
            holes.push((hole, hole_value));
        }
        let result = check.result(&telescope)?;
        let Some((fact, of)) = check.judgment_goal(result)? else {
            return Ok(None);
        };
        if !judgment.answered_by(fact) {
            return Ok(None);
        }
        match check.fits(of, part) {
            Ok(()) => {}
            Err(Refusal::Wrong(luminus_kernel::Wrong::Bound(budget))) => {
                return Err(luminus_kernel::Wrong::Bound(budget).into());
            }
            Err(_) => return Ok(None),
        }
        if holes
            .iter()
            .any(|&(hole, _)| check.run().writer.solution(hole).is_none())
        {
            return Ok(None);
        }
        let values: Vec<Value<Unknown>> = holes.iter().map(|&(_, value)| value).collect();
        let instance = check.instance(value, &values)?;
        Ok(Some((instance, result)))
    })();
    if let Ok(Some(found)) = found {
        crate::elaboration::keep(check, trial);
        return Ok(Some(found));
    }
    crate::elaboration::give_up(check, trial);
    match found {
        Ok(_) => Ok(None),
        Err(refusal) => match refusal {
            Refusal::Stuck(_) => Ok(None),
            wrong => Err(wrong),
        },
    }
}

/// The error of a judgment that does not hold, naming the type judged
/// and the part of it that fails (`language/proofs.md`, Objective,
/// Splits, Depth).
fn fails(
    check: &mut Ck<'_>,
    judgment: Judgment,
    (judged, failing): (Value<Unknown>, Value<Unknown>),
    at: At,
) -> Stop {
    let (code, message) = match judgment {
        Judgment::Objective => (
            Code::ObjectiveFails,
            "`{part}`, a part of `{type}`, depends on what a thread has seen, as an `Access`, or nothing in scope says it is objective: put it under `At`, or take a fact `Objective` of it",
        ),
        Judgment::Capturable => (
            Code::ObjectiveFails,
            "a lambda captures `{part}`, a part of `{type}`, which depends on what a thread has seen, as an `In`, or which nothing in scope says is capturable",
        ),
        Judgment::Depth => (
            Code::DepthNotBelowLevel,
            "`{type}` reaches a mask at `{part}` whose bound is not below the level",
        ),
        Judgment::Splits => (
            Code::AccessNotWhole,
            "`{part}`, in the content `{type}`, is a token that has no part, as a `Prophecy`, or one nothing in scope says splits",
        ),
    };
    let type_ = crate::printer::printed(check, judged);
    let part = crate::printer::printed(check, failing);
    check.run_mut().error(
        code,
        at,
        Message::new(message)
            .with("type", luminus_diagnostics::Value::Text(type_))
            .with("part", luminus_diagnostics::Value::Text(part)),
    )
}

/// The facts of function type of the scope that bound the `depth` of a
/// part the reading met as an atom (`language/proofs.md`, Depth): a fact
/// that ends in `depth(P) <= e` or `depth(P) < e`, its binders new
/// unknowns that `P`, compared with the part, fixes, at the values found.
/// Each is a hypothesis the term holds, read by the arithmetic as it
/// stands. O(the atoms of `depth` times the facts of function type).
pub(crate) fn depth_bounds(
    check: &mut Ck<'_>,
    own: &Own,
    reading: &luminus_kernel::Reading<Unknown>,
) -> Elab<Vec<Held>> {
    let mut parts = Vec::new();
    for stands in &reading.unknowns {
        let luminus_kernel::StandsFor::Natural(atom) = stands else {
            continue;
        };
        if let Some(part) = depth_of(check, *atom)? {
            parts.push(part);
        }
    }
    if parts.is_empty() {
        return Ok(Vec::new());
    }
    let facts = crate::unify::function_facts(check, own)?;
    let mut found = Vec::new();
    for part in parts {
        for &(value, type_) in &facts {
            if let Some(instance) = bound_at(check, value, type_, part)? {
                found.push(instance);
            }
        }
    }
    Ok(found)
}

/// The type `P` of a value `depth(P)`; none for any other value.
fn depth_of(check: &mut Ck<'_>, value: Value<Unknown>) -> Elab<Option<Value<Unknown>>> {
    let weak = check.weak_head(value)?;
    let (luminus_kernel::Shape::Rigid(_, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    if !matches!(
        check.known_head(weak)?,
        Some(luminus_terms::Known::Depth { .. })
    ) || arguments.count() != 1
    {
        return Ok(None);
    }
    Ok(Some(check.argument_at(arguments, 0)?))
}

/// A fact of function type at new unknowns for its binders, where its
/// result bounds `depth(P)` on the left and `P` compared with `part`
/// fixes every binder: the instance and its type.
fn bound_at(
    check: &mut Ck<'_>,
    value: Value<Unknown>,
    type_: Value<Unknown>,
    part: Value<Unknown>,
) -> Result<Option<Held>, Refusal<Unknown>> {
    let trial = crate::elaboration::attempt(check);
    let found = (|| {
        let mut telescope = check.telescope(type_)?;
        let mut holes = Vec::new();
        while telescope.given() < telescope.count() {
            let binder = check.parameter(&telescope)?;
            let (hole, typed) = check.hole_of(binder)?;
            let hole_value = check.value(&typed)?;
            check.give(&mut telescope, hole_value)?;
            holes.push((hole, hole_value));
        }
        let result = check.result(&telescope)?;
        // The bounded side, the first operand of the order.
        let (luminus_kernel::Shape::Neutral(neutral), _) = check.shape(result)? else {
            return Ok(None);
        };
        let Some(luminus_kernel::EliminationShape::Apply(arguments)) =
            check.neutral(neutral).elimination
        else {
            return Ok(None);
        };
        if arguments.count() == 0 {
            return Ok(None);
        }
        let left = check.argument_at(arguments, 0)?;
        let Some(bounded) = depth_of(check, left).map_err(stopped)? else {
            return Ok(None);
        };
        match check.fits(bounded, part) {
            Ok(()) => {}
            Err(Refusal::Wrong(luminus_kernel::Wrong::Bound(budget))) => {
                return Err(luminus_kernel::Wrong::Bound(budget).into());
            }
            Err(_) => return Ok(None),
        }
        if holes
            .iter()
            .any(|&(hole, _)| check.run().writer.solution(hole).is_none())
        {
            return Ok(None);
        }
        let values: Vec<Value<Unknown>> = holes.iter().map(|&(_, value)| value).collect();
        let instance = check.instance(value, &values)?;
        Ok(Some((instance, result)))
    })();
    if let Ok(Some(found)) = found {
        crate::elaboration::keep(check, trial);
        return Ok(Some(found));
    }
    crate::elaboration::give_up(check, trial);
    match found {
        Ok(_) | Err(Refusal::Stuck(_)) => Ok(None),
        Err(wrong) => Err(wrong),
    }
}

/// A stop of the walk as a refusal, for a step that reads no source.
fn stopped(stop: Stop) -> Refusal<Unknown> {
    match stop {
        Stop::Refusal(refusal) => refusal,
        _ => Refusal::Wrong(luminus_kernel::Wrong::Malformed),
    }
}
