//! The decider of a judgment read off a type, `Objective`, `Splits` or
//! `Capturable` (`language/proofs.md`), by the role of the goal's head
//! (`deciders.rs`).
//!
//! The kernel's walk reads the type (`luminus_kernel`, `judgment.rs`) and
//! asks this stage, at each part, whether a fact of the scope holds
//! there: one of the judgment's head (or of `Objective` for
//! `Capturable`) whose type converts with the part, or one of function
//! type that ends in one, its binders new unknowns, whose result
//! converts with the part and fixes every binder. The term of the hole is
//! the `decided` term of the instances used, each the fact at the values
//! found, and no certificate: the kernel reads the type again with their
//! types as the facts. A goal whose type holds an unknown not solved yet
//! waits on it.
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
use luminus_kernel::{FactAsked, Judgment, Refusal, Value};
use luminus_terms::Read as _;

/// The judgments a goal or a premise asks, every one but `Depth`.
const JUDGED: [Judgment; 6] = [
    Judgment::Objective,
    Judgment::Splits,
    Judgment::Capturable,
    Judgment::NoSize,
    Judgment::Plain,
    Judgment::NoMask,
];
use luminus_terms::Unknown;

use crate::deciders::{Answer, Failure, Goal, Proof, Said};
use crate::elaboration::{Ck, Elab, Stop, blame};

use crate::unify::Fact;

/// A fact that holds: its value and its type.
type Held = (Value<Unknown>, Value<Unknown>);

/// The decider of a judgment read off a type (`deciders.rs`), from the
/// facts of the goal: the `decided` term of the instances used, with no
/// certificate.
pub(crate) fn judged<'s>(check: &mut Ck<'_, 's>, goal: &Goal<'_>) -> Elab<Answer> {
    let type_ = goal.type_();
    let Some((judgment, part)) = check.judgment_goal(type_)? else {
        return Ok(Answer::NotMine);
    };
    // The facts of each judgment the walk may ask, its own and that of
    // a premise of an instance, kept by the head of their type.
    let mut facts: Vec<(Judgment, Vec<Fact>)> = Vec::new();
    for asked in JUDGED {
        let mut found = Vec::new();
        for &answering in JUDGED.iter().filter(|&&fact| asked.answered_by(fact)) {
            if let Some(head) = judgment_head(check, answering, part)? {
                found.extend(goal.facts_of_head(check, head)?);
            }
        }
        facts.push((asked, found));
    }
    let mut used: Vec<Held> = Vec::new();
    let mut steps: Vec<luminus_kernel::ProofStep> = Vec::new();
    let mut stopped: Option<Stop> = None;
    let walked = {
        // The walk of the judgment asks the facts as it reaches each part:
        // the one place the kernel still runs code of the elaborator, which
        // it is handed the check alone and lent the elaboration beside.
        let elaboration = &mut *check.elaboration;
        let mut answer =
            |block_check: &mut luminus_kernel::Check<'s, crate::elaboration::Writing>,
             asked: FactAsked<Unknown>| {
                let check = &mut Ck {
                    check: block_check,
                    elaboration: &mut *elaboration,
                };
                match asked {
                    FactAsked::Part(asked, asked_part) => {
                        let facts = facts
                            .iter()
                            .find(|(of, _)| *of == asked)
                            .map_or(&[][..], |(_, facts)| facts.as_slice());
                        for &fact in facts {
                            if let Some(instance) = instance(check, asked, fact, asked_part)? {
                                used.push(instance);
                                return Ok(true);
                            }
                        }
                        Ok(false)
                    }
                    // A premise of an instance that is no judgment is a part of the
                    // goal, decided under its hypotheses: its proof is a step the
                    // term names as a fact.
                    FactAsked::Premise(premise) => {
                        match goal.named_part(check, premise, &[], &mut steps) {
                            Ok(Ok(named)) => {
                                used.push((named, premise));
                                Ok(true)
                            }
                            Ok(Err(_)) => Ok(false),
                            Err(Stop::Refusal(refusal)) => Err(refusal),
                            Err(stop) => {
                                stopped.get_or_insert(stop);
                                Ok(false)
                            }
                        }
                    }
                }
            };
        check.check.judge_type(judgment, part, &mut answer)
    };
    if let Some(stop) = stopped {
        return Err(stop);
    }
    match walked {
        Ok(None) => {
            let values: Vec<Value<Unknown>> = used.iter().map(|(value, _)| *value).collect();
            let types: Vec<Value<Unknown>> = used.iter().map(|(_, type_)| *type_).collect();
            let named: Vec<luminus_kernel::Local<Unknown>> =
                steps.iter().filter_map(|step| step.names).collect();
            let locals = crate::decided::read_locals(check, goal, &types, &named)?;
            // The proofs of the premises the term holds, each a step before it.
            let result =
                Proof::decided(type_, (values, types), Vec::new(), locals).placed(&mut steps);
            Ok(Answer::Proved(Proof { steps, result }))
        }
        Ok(Some(failing)) => Ok(Answer::Fails(fails(judgment, (part, failing)))),
        Err(Refusal::Stuck(on)) if on != goal.hole() => Ok(Answer::Waits(on)),
        Err(Refusal::Stuck(_)) => Ok(Answer::NotMine),
        Err(refusal) => Err(blame(check, Stop::Refusal(refusal), goal.at())),
    }
}

/// The head a fact of a judgment is kept under: its former, read at
/// `part`, where the file reaches it.
fn judgment_head(
    check: &mut Ck<'_, '_>,
    judgment: Judgment,
    part: Value<Unknown>,
) -> Elab<Option<(usize, u32)>> {
    // `Depth` is no goal: what decided arithmetic reads of `depth`.
    let Some(name) = crate::roles::Role::of_judgment(judgment) else {
        return Ok(None);
    };
    let (run, writer) = (&mut *check.elaboration, check.check.writer_mut());
    let Some((block, member)) = run.role(name) else {
        return Ok(None);
    };
    let target = writer.import(block, member);
    let asked = crate::unify::applied(check, luminus_kernel::Callee::Member(target), &[part])?.0;
    crate::unify::head_of(check, asked)
}

/// The instance of a fact that holds at a part, with its type: the fact
/// itself where its type converts with `J(part)`, or a fact of function
/// type at new unknowns that its result, compared with the part, fixes.
/// None where it does not hold there.
fn instance(
    check: &mut Ck<'_, '_>,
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
    use crate::elaboration::Tried;
    let tried = crate::elaboration::attempt(check, |check| {
        let found = (|| {
            let mut telescope = check.telescope(type_)?;
            let mut holes = Vec::new();
            while telescope.given() < telescope.count() {
                let binder = check.parameter(&telescope)?;
                let (hole, typed) = check.hole_of(binder)?;
                let hole_value = check.value(&typed)?;
                crate::unify::give_fitted(check, &mut telescope, hole_value)?;
                holes.push((hole, hole_value));
            }
            let result = check.result(&telescope)?;
            let Some((fact, of)) = check.judgment_goal(result)? else {
                return Ok(None);
            };
            if !judgment.answered_by(fact) {
                return Ok(None);
            }
            match crate::unify::fit(check, of, part) {
                Ok(()) => {}
                Err(Refusal::Wrong(luminus_kernel::Wrong::Bound(budget))) => {
                    return Err(luminus_kernel::Wrong::Bound(budget).into());
                }
                Err(_) => return Ok(None),
            }
            if holes
                .iter()
                .any(|&(hole, _)| check.writer().solution(hole).is_none())
            {
                return Ok(None);
            }
            let values: Vec<Value<Unknown>> = holes.iter().map(|&(_, value)| value).collect();
            let instance = check.instance(value, &values)?;
            Ok(Some((instance, result)))
        })();
        Ok(match found {
            Ok(Some(found)) => Tried::Kept(found),
            Ok(None) => Tried::GivenUp(Ok(())),
            Err(refusal) => Tried::GivenUp(Err(refusal)),
        })
    })
    .map_err(stopped)?;
    match tried {
        Tried::Kept(found) => Ok(Some(found)),
        Tried::GivenUp(Ok(()) | Err(Refusal::Stuck(_))) => Ok(None),
        Tried::GivenUp(Err(wrong)) => Err(wrong),
    }
}

/// The error of a judgment that does not hold, naming the type judged
/// and the part of it that fails (`language/proofs.md`, Objective,
/// Splits, Depth).
fn fails(judgment: Judgment, (judged, failing): (Value<Unknown>, Value<Unknown>)) -> Failure {
    let (code, template) = said(judgment);
    Failure::refuted_by(
        code,
        Said::Judged(Judged {
            template,
            judged,
            failing,
        }),
        Vec::new(),
        Vec::new(),
    )
}

/// What the message of a judgment that does not hold is made from
/// (`deciders::Said`): its template, the type judged and the part that
/// fails, printed only when the message is made.
pub(crate) struct Judged {
    template: &'static str,
    judged: Value<Unknown>,
    failing: Value<Unknown>,
}

impl Judged {
    /// The message, the type and the part printed where the walk stands.
    pub(crate) fn message(&self, check: &mut Ck<'_, '_>) -> Message {
        let type_ = crate::printer::printed(check, self.judged);
        let part = crate::printer::printed(check, self.failing);
        Message::new(self.template)
            .with("type", luminus_diagnostics::Value::Text(type_))
            .with("part", luminus_diagnostics::Value::Text(part))
    }
}

/// The code and the template of the error of a judgment that does not
/// hold.
fn said(judgment: Judgment) -> (Code, &'static str) {
    match judgment {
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
        Judgment::NoSize => (
            Code::NoSizeFails,
            "`{part}`, a part of `{type}`, has a byte, or nothing in scope says it has none",
        ),
        Judgment::Plain => (
            Code::ValidFails,
            "`{part}`, a part of `{type}`, asks more of its bytes than to be numbers, as an address, a tag or an erased field does, or nothing in scope says it is plain",
        ),
        Judgment::NoMask => (
            Code::OfItsThreadStored,
            "`{part}`, a part of `{type}`, is of its thread, as a `Mask` or an `Opened` is, or nothing in scope says it is not",
        ),
    }
}

/// The facts of function type of the scope that bound the `depth` of a
/// part the reading met as an atom (`language/proofs.md`, Depth): a fact
/// that ends in `depth(P) <= e` or `depth(P) < e`, its binders new
/// unknowns that `P`, compared with the part, fixes, at the values found.
/// Each is a hypothesis the term holds, read by the arithmetic as it
/// stands. O(the atoms of `depth` times the facts of function type).
pub(crate) fn depth_bounds(
    check: &mut Ck<'_, '_>,
    goal: &crate::deciders::Goal<'_>,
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
    let facts = goal.function_facts(check)?;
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
fn depth_of(check: &mut Ck<'_, '_>, value: Value<Unknown>) -> Elab<Option<Value<Unknown>>> {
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
    check: &mut Ck<'_, '_>,
    value: Value<Unknown>,
    type_: Value<Unknown>,
    part: Value<Unknown>,
) -> Result<Option<Held>, Refusal<Unknown>> {
    use crate::elaboration::Tried;
    let tried = crate::elaboration::attempt(check, |check| {
        let found = (|| {
            let mut telescope = check.telescope(type_)?;
            let mut holes = Vec::new();
            while telescope.given() < telescope.count() {
                let binder = check.parameter(&telescope)?;
                let (hole, typed) = check.hole_of(binder)?;
                let hole_value = check.value(&typed)?;
                crate::unify::give_fitted(check, &mut telescope, hole_value)?;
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
            match crate::unify::fit(check, bounded, part) {
                Ok(()) => {}
                Err(Refusal::Wrong(luminus_kernel::Wrong::Bound(budget))) => {
                    return Err(luminus_kernel::Wrong::Bound(budget).into());
                }
                Err(_) => return Ok(None),
            }
            if holes
                .iter()
                .any(|&(hole, _)| check.writer().solution(hole).is_none())
            {
                return Ok(None);
            }
            let values: Vec<Value<Unknown>> = holes.iter().map(|&(_, value)| value).collect();
            let instance = check.instance(value, &values)?;
            Ok(Some((instance, result)))
        })();
        Ok(match found {
            Ok(Some(found)) => Tried::Kept(found),
            Ok(None) => Tried::GivenUp(Ok(())),
            Err(refusal) => Tried::GivenUp(Err(refusal)),
        })
    })
    .map_err(stopped)?;
    match tried {
        Tried::Kept(found) => Ok(Some(found)),
        Tried::GivenUp(Ok(()) | Err(Refusal::Stuck(_))) => Ok(None),
        Tried::GivenUp(Err(wrong)) => Err(wrong),
    }
}

/// A stop of the walk as a refusal, for a step that reads no source.
fn stopped(stop: Stop) -> Refusal<Unknown> {
    match stop {
        Stop::Refusal(refusal) => refusal,
        _ => Refusal::Wrong(luminus_kernel::Wrong::Malformed),
    }
}
