//! The decider of a judgment read off a type, `Objective`, `Splits` or
//! `Capturable` (`language/proofs.md`), by the role of the goal's head
//! (`table.rs`).
//!
//! The walk of a finished term reads the type (`luminus_rules`, `judgment.rs`)
//! with the facts of the scope as data, and calls nothing here: a fact of
//! the judgment's head (or of `Objective` for `Capturable`) holds at a
//! part its type converts with, and one of function type that ends in
//! one at a part the rules find its binders for. A premise of an
//! instance that is no judgment the walk takes to hold and hands back
//! where it read it; this stage then searches each, in the walk's order,
//! a part of the goal (`Goal::named_part`), and the judgment fails at the
//! first that fails, where the walk would have stopped. The term of the
//! hole is the `decided` term of the instances and the premises used, in
//! the order read, each fact at the values found, and no certificate: the
//! rules read the type again with their types as the facts. A goal
//! whose type holds an unknown not solved yet waits on it, and is asked
//! again whole once it is solved, as every decider is.
//!
//! The facts of the scope are kept by the head of their type (`luminus_checker_asking`, `unify.rs`,
//! `Hypotheses`), so a part is asked the facts of one judgment alone. The
//! term holds the instances used and no certificate. A part that does not
//! hold is LUS3007 for `Objective` and `Capturable`, LUS4019 for `Splits`,
//! and LUS3006 for a `depth` not below the level.
//!
//! Time: the walk, at each part one comparison for each fact of the
//! judgment's head in scope, and a search for each premise owed. Space:
//! the instances used.

use crate::view::Searching;
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_report::blame::blame;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::holder::HoldsChecker;
use luminus_diagnostics::{Code, Message};
use luminus_rules::HoldsConverting;
use luminus_rules::{FactRead, JudgedFacts, Judgment, Premises, Value};

/// The judgments a goal or a premise asks, every one but `Depth`.
const JUDGED: [Judgment; 7] = [
    Judgment::Objective,
    Judgment::Splits,
    Judgment::Capturable,
    Judgment::NoSize,
    Judgment::Plain,
    Judgment::NoMask,
    Judgment::OneValue,
];

use crate::answer::{Answer, Failure, Proof, Said};
use crate::goal::Goal;
use luminus_checker_state::checker::{Stop, Stopping};

use luminus_checker_asking::unify::Fact;

/// A fact that holds: its value and its type.
type Held = (Value, Value);

/// The decider of a judgment read off a type (`table.rs`), from the
/// facts of the goal: the `decided` term of the instances used, with no
/// certificate.
// tidy(decides fact_read_owed): a premise the walk owes, searched as a part of the goal
// (`Goal::named_part`)
pub(crate) fn judged<'s>(check: &mut Searching<'_, 's>, goal: &Goal<'_>) -> Stopping<Answer> {
    let type_ = goal.type_();
    let Some((judgment, part)) = check.checker.rules.converting().judgment_goal(type_)? else {
        return Ok(Answer::NotMine);
    };
    // The facts of every judgment the walk may ask, its own and that of
    // a premise of an instance, in the order of `JUDGED`: the walk reads
    // those that answer for the judgment it asks, in that order.
    let mut facts: Vec<Fact> = Vec::new();
    for answering in JUDGED {
        if let Some(head) = judgment_head(&mut check.asking(), answering, part)? {
            facts.extend(goal.facts_of_head(check, head)?);
        }
    }
    let given: Vec<Value> = facts.iter().map(|&(_, type_)| type_).collect();
    let mut read = Vec::new();
    let walked = check.checker.rules.converting().judge_type(
        judgment,
        part,
        &mut JudgedFacts::Given(&given),
        Premises::Owed,
        &mut read,
    );
    // What the walk read, in its order: the instance of each fact, and a
    // part of the goal for each premise it owes, the first that fails
    // failing the judgment where the walk would have stopped.
    let mut used: Vec<Held> = Vec::new();
    let mut steps: Vec<luminus_rules::ProofStep> = Vec::new();
    for read in read {
        match read {
            FactRead::Fact {
                place,
                binders,
                type_,
            } => {
                let (value, _) = facts[place];
                used.push((
                    check.checker.rules.converting().instance(value, &binders)?,
                    type_,
                ));
            }
            FactRead::Owed { premise, failing } => {
                match goal.named_part(check, premise, &[], &mut steps) {
                    Ok(Ok(named)) => used.push((named, premise)),
                    Ok(Err(Answer::Waits(on))) => return Ok(Answer::Waits(on)),
                    Ok(Err(_)) => {
                        return Ok(Answer::Fails(fails(judgment, (part, failing))));
                    }
                    Err(Stop::Reported) => return Err(Stop::Reported),
                    Err(stop) => return refused(check.checker, goal, stop),
                }
            }
        }
    }
    match walked {
        Ok(None) => {
            let values: Vec<Value> = used.iter().map(|(value, _)| *value).collect();
            let types: Vec<Value> = used.iter().map(|(_, type_)| *type_).collect();
            let named: Vec<luminus_rules::Local> =
                steps.iter().filter_map(|step| step.names).collect();
            let closed = match crate::decided::closed_goal(check.checker(), goal, &types, &named)? {
                Ok(closed) => closed,
                Err(answer) => return Ok(answer),
            };
            // The proofs of the premises the term holds, each a step before it.
            let result = Proof::decided(closed, values, Vec::new()).placed(&mut steps);
            Ok(Answer::Proved(Proof { steps, result }))
        }
        Ok(Some(failing)) => Ok(Answer::Fails(fails(judgment, (part, failing)))),
        Err(refusal) => refused(check.checker, goal, refusal.into()),
    }
}

/// What a refusal of the walk or of a premise answers: a wait on an
/// unknown other than the goal's own, which is no goal of this decider
/// yet, and otherwise what is blamed where the goal stands.
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "every stop but a wait is handed to `blame`, which names each"
)]
// tidy(waits stop_waits): the walk of a judgment that waits answers the driver of deciders, which
// weighs it among the deciders (`answer.rs`, `Answer`)
fn refused(check: &mut Checker<'_>, goal: &Goal<'_>, stop: Stop) -> Stopping<Answer> {
    match stop {
        Stop::Waits(on) if on != goal.hole() => Ok(Answer::Waits(on)),
        Stop::Waits(_) => Ok(Answer::NotMine),
        stop => Err(blame(check, stop, goal.at())),
    }
}

/// The head a fact of a judgment is kept under: its former, read at
/// `part`, where the file reaches it.
fn judgment_head(
    check: &mut Asking<'_, '_>,
    judgment: Judgment,
    part: Value,
) -> Stopping<Option<(usize, u32)>> {
    // `Depth` is no goal: what decided arithmetic reads of `depth`.
    let Some(name) = luminus_names::role_table::Role::of_judgment(judgment) else {
        return Ok(None);
    };
    let Some(former) = check.checker.members.offered(name) else {
        return Ok(None);
    };
    let target = former.target(check.checker);
    let asked = luminus_checker_asking::unify::applied(
        check,
        luminus_rules::Callee::Member(target),
        &[part],
    )?
    .0;
    luminus_checker_asking::unify::head_of(check, asked)
}

/// The error of a judgment that does not hold, naming the type judged
/// and the part of it that fails (`language/proofs.md`, Objective,
/// Splits, Depth).
fn fails(judgment: Judgment, (judged, failing): (Value, Value)) -> Failure {
    let (code, section, template) = said(judgment);
    Failure::refuted_by(
        code,
        section,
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
/// (`answer::Said`): its template, the type judged and the part that
/// fails, printed only when the message is made.
pub(crate) struct Judged {
    template: &'static str,
    judged: Value,
    failing: Value,
}

impl Judged {
    /// The message, the type and the part printed where the walk stands.
    pub(crate) fn message(&self, check: &mut Checker<'_>) -> Message {
        let type_ = luminus_checker_report::printer::printed(check, self.judged);
        let part = luminus_checker_report::printer::printed(check, self.failing);
        Message::new(self.template)
            .with("type", luminus_diagnostics::Value::Text(type_))
            .with("part", luminus_diagnostics::Value::Text(part))
    }
}

/// The code, the section of its rule and the template of the error of a
/// judgment that does not hold.
fn said(judgment: Judgment) -> (Code, &'static str, &'static str) {
    match judgment {
        Judgment::Objective => (
            Code::ObjectiveFails,
            "proofs.md#objective",
            "`{part}`, a part of `{type}`, depends on what a thread has seen, as an `Access`, or nothing in scope says it is objective: put it under `At`, or take a fact `Objective` of it",
        ),
        Judgment::Capturable => (
            Code::ObjectiveFails,
            "proofs.md#objective",
            "a lambda captures `{part}`, a part of `{type}`, which depends on what a thread has seen, as an `In`, or which nothing in scope says is capturable",
        ),
        Judgment::Depth => (
            Code::DepthNotBelowLevel,
            "proofs.md#depth",
            "`{type}` reaches a mask at `{part}` whose bound is not below the level",
        ),
        Judgment::Splits => (
            Code::AccessNotWhole,
            "proofs.md#splits",
            "`{part}`, in the content `{type}`, is a token that has no part, as a `Prophecy`, or one nothing in scope says splits",
        ),
        Judgment::NoSize => (
            Code::NoSizeFails,
            "proofs.md#no-size",
            "`{part}`, a part of `{type}`, has a byte, or nothing in scope says it has none",
        ),
        Judgment::Plain => (
            Code::ValidFails,
            "proofs.md#valid",
            "`{part}`, a part of `{type}`, asks more of its bytes than to be numbers, as an address, a tag or an erased field does, or nothing in scope says it is plain",
        ),
        Judgment::OneValue => (
            Code::OneValueFails,
            "proofs.md#onevalue",
            "`{part}`, a part of `{type}`, has more than one value, or nothing in scope says it has one",
        ),
        Judgment::NoMask => (
            Code::OfItsThreadStored,
            "concurrency.md#invariants",
            "`{part}`, a part of `{type}`, is of its thread, as a `Mask` or an `Opened` is, or nothing in scope says it is not",
        ),
    }
}
