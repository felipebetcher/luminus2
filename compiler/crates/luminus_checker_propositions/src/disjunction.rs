//! A disjunction (`language/proofs.md`, Decided holes, Disjunction): a
//! goal of an erased `type` of two constructors or more, each with
//! fields and each field a proposition or a disjunction, as `Or` and
//! `Lexicographic`,
//! which the driver asks where no decider has its head and it is not of
//! one constructor (`driver.rs`, `asked`).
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
//! for each field of the last case, and one probe for each branch of the
//! chain of decisions, asked in turn as a loop (`chain`). Space: the
//! proof, and one level of the chain for each case decided.

use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_diagnostics::{Code, Message};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsWriting;
use luminus_rules::Nesting;
use luminus_rules::TypingReads;
use luminus_rules::enumerations::DecisionForm;
use luminus_rules::terms::ConstructorNumber;
use luminus_rules::{Local, ProofCase, ProofPart, ProofStep, Value};

use luminus_checker_goals::answer::{Answer, Failure, Proof};
use luminus_checker_goals::goal::Goal;
use luminus_checker_goals::view::Searching;
use luminus_checker_state::checker::Stopping;

/// A case of the disjunction: its number, and its fields, each a new
/// variable and its type.
struct Case {
    number: ConstructorNumber,
    fields: Vec<(Local, Value)>,
}

/// The decision of a case, a value and its type.
type Decision = (Value, Value);

/// The decider of a disjunction.
// tidy(waits carried): passes: the first wait passes up where no case decides; one that decides
// answers for good
pub fn disjunction(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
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
            [(_, field)] => {
                luminus_checker_goals::decisions::decision_value(check, goal.at(), *field)?
            }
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
fn cases(check: &mut Searching<'_, '_>, type_: Value) -> Stopping<Option<Vec<Case>>> {
    // A goal is erased: a type of which a value runs is data.
    if check.checker.rules.converting().class_of(type_)?.in_program != luminus_rules::Answer::No {
        return Ok(None);
    }
    let Some((mentioned, _)) = luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        type_,
    )?
    else {
        return Ok(None);
    };
    let Some(block) = mentioned.block else {
        return Ok(None);
    };
    let count = match check
        .checker
        .members
        .constructors(Some(block), mentioned.member)
    {
        Some(constructors) if constructors.len() >= 2 => constructors.len(),
        _ => return Ok(None),
    };
    let mut found = Vec::with_capacity(count);
    for number in ConstructorNumber::each(count) {
        let mut fields: Vec<(Local, Value)> = Vec::new();
        let Some(mut record) = check
            .checker
            .rules
            .writing()
            .constructor_fields_of(type_, number)?
        else {
            return Ok(None);
        };
        while let Some(field) = check.checker.rules.writing().next_record_field(&record)? {
            // A field is a goal: a proposition, or a disjunction.
            if !check.checker.rules.converting().is_proposition(field)?
                && check.nested(|check| cases(check, field))?.is_none()
            {
                return Ok(None);
            }
            let local = check.checker.rules.writing().proof_binder(field);
            luminus_checker_asking::unify::give_record_field(
                &mut check.asking(),
                &mut record,
                Value::local(local),
            )?;
            fields.push((local, field));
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
// tidy(waits carried): passes: a field that waits passes up with the answers that are no proof
fn fields_proved(
    check: &mut Searching<'_, '_>,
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
                        other @ (Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => {
                            return Ok(Err(other));
                        }
                    }
                }
                let given: Vec<Value> = case
                    .fields
                    .iter()
                    .map(|&(local, _)| Value::local(local))
                    .collect();
                let Some(value) = luminus_checker_asking::unify::constructor_fields(
                    &mut check.asking(),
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
                Err(answer) => Tried::GivenUp(answer.unproved(check.checker)),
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
/// hypotheses, and the last case where none is left. The `.No` of each
/// case is decided under the probe of the `.No` before it, so the probes
/// nest as the proof does; they are asked in turn, as a loop
/// (`Typing::probing_in_turn`), and the proof is made innermost first as
/// they close. O(the cases), each a `.Yes` probed beside, with no level
/// of the stack for each.
fn chain(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    type_: Value,
    decided: &[(&Case, Decision)],
    last: &Case,
    more: Vec<(Value, Value)>,
) -> Stopping<Result<Proof, Answer>> {
    let mut chain = Chain {
        goal,
        type_,
        decided,
        last,
        more,
        levels: Vec::new(),
        inner: None,
    };
    if let Some(first) = chain.begin(check)? {
        luminus_rules::Typing::probing_in_turn(check, first, &mut chain)?;
    }
    chain
        .inner
        .ok_or_else(|| luminus_rules::Wrong::malformed().into())
}

/// The cases of a chain in work: those whose `.No` is open, outermost
/// first, the hypotheses the rest is decided with, and the proof of the
/// innermost level that ended.
struct Chain<'g, 'c> {
    goal: &'g Goal<'g>,
    type_: Value,
    decided: &'c [(&'c Case, Decision)],
    last: &'c Case,
    more: Vec<(Value, Value)>,
    levels: Vec<Level>,
    inner: Option<Result<Proof, Answer>>,
}

/// A case of the chain: the variable its decision is matched on, the
/// decision and its type, the branches made, and what its `.No` binds;
/// `ended` where its `.No` bound what no branch can be written with, so
/// what the level answers is the innermost proof as it is.
struct Level {
    variable: Local,
    decision: Decision,
    branches: Vec<ProofCase>,
    no: Option<luminus_checker_goals::case_readers::CaseBound>,
    ended: bool,
}

impl Chain<'_, '_> {
    /// The next case, under the probes open: its `.Yes` probed and made,
    /// and the `.No` to probe; or none where no case is left, the last
    /// case proved, or the case ended.
    fn begin(
        &mut self,
        check: &mut Searching<'_, '_>,
    ) -> Stopping<Option<luminus_rules::ProbeAsked>> {
        let Some(&(case, decision)) = self.decided.get(self.levels.len()) else {
            self.inner = Some(fields_proved(
                check, self.goal, self.type_, self.last, &self.more,
            )?);
            return Ok(None);
        };
        let (_, decision_type) = decision;
        let variable = check.checker.rules.writing().proof_binder(decision_type);
        let environment = check.checker.rules.writer().environment_now();
        let type_ = self.type_;
        let yes = DecisionForm::Yes.number();
        let asked = (decision_type, Value::local(variable), yes, environment);
        let probed = luminus_rules::Typing::probing(check, asked, |check, probe| {
            let Some(bound) = single_field(&mut check.asking(), probe)? else {
                return Ok(None);
            };
            // `.Yes(p)`: the case at `p`.
            let branch = luminus_checker_asking::unify::constructor_fields(
                &mut check.asking(),
                type_,
                case.number,
                &[Value::local(bound.fields[0])],
            )
            .map(|at| {
                at.and_then(|at| at.value)
                    .map(Proof::value)
                    .ok_or(Answer::NotMine)
            });
            // A failure says the case as the probe refined it.
            let branch = match branch {
                Ok(Err(answer)) => Ok(Err(answer.said_here(check.checker))),
                other => other,
            };
            Ok::<_, luminus_checker_state::checker::Stop>(Some((bound, branch)))
        })?;
        let mut branches = Vec::with_capacity(2);
        match probed {
            None => {}
            Some(probed) => {
                let Some((bound, branch)) = probed? else {
                    self.inner = Some(Err(Answer::NotMine));
                    return Ok(None);
                };
                match branch? {
                    Ok(proof) => branches.push(ProofCase {
                        number: yes,
                        fields: bound.fields,
                        hypotheses: bound.hypotheses,
                        steps: proof.steps,
                        result: proof.result,
                    }),
                    Err(answer) => {
                        self.inner = Some(Err(answer));
                        return Ok(None);
                    }
                }
            }
        }
        self.levels.push(Level {
            variable,
            decision,
            branches,
            no: None,
            ended: false,
        });
        Ok(Some((
            decision_type,
            Value::local(variable),
            DecisionForm::No.number(),
            environment,
        )))
    }

    /// The proof of a level whose branches are made: the `match` on its
    /// decision.
    fn made(&self, level: Level) -> Proof {
        let (decision, decision_type) = level.decision;
        let cases = ProofPart::Cases {
            scrutinee: level.variable,
            motive: Box::new(ProofPart::Value(self.goal.type_())),
            branches: level.branches,
            over: None,
        };
        let binders = vec![(level.variable, ProofPart::Value(decision_type), None)];
        Proof {
            steps: vec![ProofStep {
                type_: ProofPart::FunctionType {
                    binders: binders.clone(),
                    result: Box::new(ProofPart::Value(self.goal.type_())),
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
                vec![ProofPart::Value(decision)],
            ),
        }
    }
}

impl<'s> luminus_rules::ProbesInTurn<Searching<'_, 's>> for Chain<'_, '_> {
    type Error = luminus_checker_state::checker::Stop;

    /// Under the `.No(n)` of the innermost case: `n` among the hypotheses,
    /// and the next case begun.
    fn under(
        &mut self,
        check: &mut Searching<'_, 's>,
        probe: &luminus_rules::Probe,
    ) -> Stopping<Option<luminus_rules::ProbeAsked>> {
        let Some(bound) = single_field(&mut check.asking(), probe)? else {
            if let Some(level) = self.levels.last_mut() {
                level.ended = true;
            }
            self.inner = Some(Err(Answer::NotMine));
            return Ok(None);
        };
        let field = bound.fields[0];
        self.more
            .push((Value::local(field), check.checker.rules.local_type(field)));
        if let Some(level) = self.levels.last_mut() {
            level.no = Some(bound);
        }
        self.begin(check)
    }

    /// The `.No` of the innermost case fits no value: its `.Yes` alone.
    fn unfit(&mut self, _: &mut Searching<'_, 's>) -> Stopping<()> {
        let level = self.levels.pop().ok_or(luminus_rules::Wrong::malformed())?;
        self.inner = Some(Ok(self.made(level)));
        Ok(())
    }

    /// The innermost case, as its `.No` closes: the rest made its branch.
    fn closing(&mut self, check: &mut Searching<'_, 's>, _: &luminus_rules::Probe) -> Stopping<()> {
        let mut level = self.levels.pop().ok_or(luminus_rules::Wrong::malformed())?;
        if level.ended {
            return Ok(());
        }
        let branch = self.inner.take().ok_or(luminus_rules::Wrong::malformed())?;
        // A failure says the case as the probe refined it.
        let branch = branch.map_err(|answer| answer.said_here(check.checker));
        self.inner = Some(match (branch, level.no.take()) {
            (Ok(proof), Some(bound)) => {
                level.branches.push(ProofCase {
                    number: DecisionForm::No.number(),
                    fields: bound.fields,
                    hypotheses: bound.hypotheses,
                    steps: proof.steps,
                    result: proof.result,
                });
                Ok(self.made(level))
            }
            (Ok(_), None) => return Err(luminus_rules::Wrong::malformed().into()),
            (Err(answer), _) => Err(answer),
        });
        Ok(())
    }
}

/// What the branch of a probe binds, where it binds one field and no
/// hypothesis, as a branch of a decision does; none for any other.
fn single_field(
    check: &mut Asking<'_, '_>,
    probe: &luminus_rules::Probe,
) -> Stopping<Option<luminus_checker_goals::case_readers::CaseBound>> {
    Ok(
        luminus_checker_goals::case_readers::case_bound(check, probe)?
            .filter(|bound| bound.fields.len() == 1 && bound.hypotheses.is_empty()),
    )
}
