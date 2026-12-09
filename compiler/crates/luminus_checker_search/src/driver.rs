//! The one driver of the deciders (`language/proofs.md`, Decided holes).
//!
//! **The head.** The goal is read a step at a time (`Check::read_goal_head`,
//! the one reader of a goal's head, which `decide`, the table of
//! instances and the rules' judgments and arithmetic read through): a
//! function type is opened, its binders new variables that are
//! hypotheses of its result; a call of a member, or a former, whose role
//! has a decider in the table (`table.rs`) is that decider's goal; any
//! other call is opened one step and read again. So `Filled(x)`,
//! `Solid(T)` and `Not(P)` find their decider before they compute to what
//! they stand for. A goal whose head has no decider is the arithmetic's
//! where the rules' reading reads it (`decided.rs`), and otherwise one of
//! one constructor (`one_constructor.rs`).
//! Where the head's decider does not prove the goal, the rules the
//! library states of the head (`Gives`, `conditional.rs`, `by_rules`) are asked, each
//! condition a part; a condition neither proved nor refuted is a split
//! for cases. Lean's `aesop` and Isabelle's introduction rules are such
//! rules, indexed by the head of the goal.
//!
//! **The driver** stands where the hole was made and under the
//! refinement it was made under (`luminus_checker_asking`, `unify.rs`, `in_own_scope`), then:
//!
//! - writes the proof under the binders opened (`Check::solve_proof`),
//!   where it is checked against the type of the hole;
//! - sets aside a hypothesis whose proof holds the hole, and decides
//!   again without it; a hole that may come to stand in a proof it uses,
//!   as the name of a statement reserved in front of its call, waits
//!   until that is solved (`goal.rs`, `danger`);
//! - where a goal waits on an unknown, or fails where a hypothesis or the
//!   goal holds an unknown not solved yet, keeps the hypotheses of the
//!   scope and waits on it, a wait the driver of stages keeps
//!   (`luminus_checker_tokens`, `stages.rs`, `stages`): it is asked again when
//!   the unknown is solved, and when the definition ends;
//! - asks a contradiction in scope where the decider of the head did not
//!   prove the goal (`language/proofs.md`, Contradiction): after a
//!   failure, and at the end of the definition after any answer; the
//!   proof is the `match` with no branch on a proof of `Empty`, written
//!   at the goal; and where that does not prove it either, cases on what
//!   the goal waits on (`cases.rs`);
//! - reports a failure at the end of the definition, or at once where
//!   nothing it read waits (`report.rs`).
//!
//! **A proof is parts, written once.** The decider, the contradiction and
//! cases each give a proof as parts and write nothing (`proved`); the
//! driver writes it at the hole. A branch of a proof by cases and a part
//! of a goal (`goal.rs`, `Goal::part`) are asked of `proved` again, the
//! part through the door the driver sets in the search's part
//! (`DRIVER_ABOVE`, `search_kept`), so no decider names the driver.
//!
//! A goal asked quietly, by a search that looks elsewhere where it does
//! not hold, is written to a hole of its own and answered (`quietly`).
//!
//! Time: the steps of the head, then the decider's; the contradiction
//! and cases only where the goal is not proved. Space: the hypotheses and
//! the proof.

use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_goals::view::Failing;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::waited::{AnswerOrWait, Unwritten, Waited};
use luminus_rules::ConversionReads;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;

use luminus_rules::terms::Unknown;
use luminus_rules::{Budget, Expected, GoalHead, ProofPart, Value};

use crate::contradiction::refuted;
use crate::one_constructor::one_constructor;
use crate::report::reported;
use crate::table::{Decider, Played, played_at};
use luminus_checker_asking::unify::{Own, in_own_scope};
use luminus_checker_goals::answer::{Answer, Failure, Proof, Quietly, Refutation};
use luminus_checker_goals::goal::{
    Aside, Danger, DriverAbove, Given, Goal, Split, Whole, Within, danger,
};
use luminus_checker_goals::view::{SearchKept, Searching};
use luminus_checker_report::blame::blame;
use luminus_checker_state::checker::Where;
use luminus_checker_state::checker::{Reading as _, Stop, Stopping};
use luminus_checker_state::holder::HoldsChecker;
use luminus_names::names::{At, Place};
use luminus_names::role_table::Role;

/// When a goal is asked.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum When {
    /// At the end of a statement, or when what it waited on is solved: a
    /// goal that reads what is not solved yet waits.
    Statement,
    /// At the end of the definition: nothing more will be solved.
    Last,
    /// By a search that looks elsewhere where the goal does not hold: no
    /// error, and a wait passes up to whoever asked (`quietly`).
    Quietly,
}

/// What the driver did with a hole. Its wait is the driver's answer for
/// the hole, which each of its three readers turns into `Stop::Waits`,
/// keeps as a hole left to the stages, or, where the definition ends and
/// nothing more is solved, reads as open (`decide`, `quietly`,
/// `hole_quietly`).
// tidy(keeps_wait): the one driver's outcome for a hole, which each of its three readers turns into
// `Stop::Waits`, keeps as a hole left to the stages, or reads as open where the definition ends
enum Outcome {
    Solved,
    Failed(Failure),
    /// Open, waiting on that unknown.
    Waits(Unknown),
    /// Open, with no answer.
    Open,
}

/// What the driver did with a hole asked at the end of a statement or of
/// the definition. Where it waits on an unknown to be asked again, with
/// nothing else to answer it meanwhile, that is `Stop::Waits`, which the
/// driver of stages keeps (`luminus_checker_tokens`, `stages.rs`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Decision {
    /// Its proof is written.
    Solved,
    /// No decider answered it.
    Open,
}

/// The hole of `own` decided where it stands, under the refinement it was
/// made under, which standing there put in force (`in_own_scope`), of its
/// type `goal`. A failure is reported where `when` says so. Asked by the
/// driver of stages alone (`ByStages`).
// tidy(waits carried): answers: a wait is open but at a statement, where it passes up; the decision
// is asked again
pub fn decide(
    check: &mut Searching<'_, '_>,
    _: &luminus_checker_asking::instances::ByStages,
    own: &Own,
    goal: Value,
    at: impl Where,
    when: When,
) -> Stopping<Decision> {
    let at = at.place(&check.checker.here);
    let given = check.searching.kept_hypotheses(own.unknown());
    let outcome = run(check, own, goal, at, when, given);
    // What the rules refused on the way is said where the hole stands.
    let outcome = outcome.map_err(|stop| blame(check.checker, stop, at))?;
    match outcome {
        Outcome::Solved => Ok(Decision::Solved),
        Outcome::Waits(on) if when == When::Statement => {
            Err(luminus_checker_state::checker::waits(on))
        }
        Outcome::Failed(_) | Outcome::Waits(_) | Outcome::Open => Ok(Decision::Open),
    }
}

/// What a goal asked quietly and not proved gives back out of its
/// attempt (`quietly`): of a refutation, what its asker keeps. A wait on
/// an unknown older than the attempt leaves it as `Stop::Waits`.
enum Unanswered<R> {
    Refuted(R),
    Stopped(Budget),
    NoAnswer,
}

/// What is refuted leaves as what of it may (`Leaves::left`).
impl<R: luminus_checker_state::checker::Leaves> luminus_checker_state::checker::Leaves
    for Unanswered<R>
{
    fn left(self) -> Self {
        match self {
            Self::Refuted(refuted) => Self::Refuted(refuted.left()),
            other @ (Self::Stopped(_) | Self::NoAnswer) => other,
        }
    }
}

/// A hole of the type `goal`, made where the walk stands and decided
/// quietly there: its proof is written to it, or why it is not. A hole
/// not proved is given up, but one whose decision waits on an unknown
/// where `left` names what it says where it fails: that one is left to
/// the stages, which decide it once what it read is solved, as any hole
/// (`luminus_checker_tokens`, `stages.rs`, `stages`), and its term stands
/// as a proof does, `Proved`. Where `left` is none, a hole that waits is
/// given up and the wait passed up (`Stop::Waits`).
/// What deciding did is kept either way: the caller makes the attempt,
/// and makes what it reads of a refutation while the walk stands here.
/// It reads the hypotheses where the walk stands, so a decider never asks
/// it: inside one a question is a part of its goal (`Goal::part`).
// tidy(decides quietly): the two declared
// tidy(decides question_budget): refuses where a question is in work
// tidy(decides in_own_scope): a goal asked quietly, outside every decider (it refuses inside one)
// tidy(waits carried): answers where a part failed: the hole rests on the failure said; else the
// wait passes up
pub fn hole_quietly(
    check: &mut Searching<'_, '_>,
    goal: Value,
    at: impl Where,
    left: Option<Failing>,
) -> Stopping<(Quietly<(), Refutation>, Unknown, luminus_rules::Typed)> {
    if check.searching.question_budget().is_some() {
        return Err(luminus_rules::Wrong::malformed().into());
    }
    let at = at.place(&check.checker.here);
    let expected = check.typing().as_type(goal)?;
    let (hole, typed) = luminus_checker_asking::unify::unknown_at(
        check.checker(),
        expected,
        at,
        luminus_checker_state::unknowns::Purpose::Hole,
    )?;
    let outcome = in_own_scope(check, hole, |check, own| {
        run(check, own, goal, at, When::Quietly, None)
    })??;
    let answer = match outcome {
        Outcome::Solved => Quietly::Proved(()),
        Outcome::Failed(Failure::Refuted(refutation)) => Quietly::Refuted(refutation),
        Outcome::Failed(Failure::Stopped(budget)) => Quietly::Stopped(budget),
        Outcome::Waits(on) => match left {
            Some(failing) => {
                check.searching.fails_saying(hole, failing);
                Quietly::Proved(())
            }
            None => {
                check.typing().give_up_entry(hole)?;
                return Err(luminus_checker_state::checker::waits(on));
            }
        },
        Outcome::Open => Quietly::NoAnswer,
    };
    if matches!(answer, Quietly::Refuted(_) | Quietly::NoAnswer) {
        check.typing().give_up_entry(hole)?;
    }
    Ok((answer, hole, typed))
}

/// A goal decided quietly where the walk stands, a hole of its own made
/// there: its proof, or why there is none. `at` is where it is asked, the
/// place of the hole where none is given; `given` are the hypotheses, or
/// those of the scope where none are. What deciding did is given up where
/// it is not proved; of a refutation, what `kept` takes of it leaves, made
/// before (`Said`).
// tidy(decides in_own_scope): the same
// tidy(decides question_budget): refuses where a question is in work and no hypotheses are given
// tidy(decides stop_refusal): a goal asked quietly: the bound is handed on first, and any other
// refusal is no answer
// tidy(waits carried): answers for good on an unknown the attempt made, which it takes back; an
// older wait passes up
pub fn quietly<R: luminus_checker_state::checker::Leaves>(
    check: &mut Searching<'_, '_>,
    goal: Value,
    at: Option<At>,
    given: Option<&[(Value, Value)]>,
    kept: fn(&mut Searching<'_, '_>, Refutation) -> R,
) -> Stopping<Quietly<Value, R>> {
    let at = at.map(|at| check.checker.here.place(at));
    // A goal with no hypotheses given reads those where the walk stands,
    // so a decider never asks one: inside one a question is a part of its
    // goal (`Goal::part`).
    if given.is_none() && check.searching.question_budget().is_some() {
        return Err(luminus_rules::Wrong::malformed().into());
    }
    // An unknown the attempt makes is gone once it is given up: what
    // waits on one waits on nothing that outlives the attempt.
    let older = luminus_checker_state::checker::unknowns(check.checker).made();
    let given: Option<Given> = given.map(Into::into);
    use luminus_checker_state::checker::Tried;
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let made = (|| {
            let (hole, typed) = check.checker.rules.writing().hole_of(goal)?;
            let at = at.unwrap_or_else(|| {
                luminus_checker_state::checker::unknowns(check.checker)
                    .entry(hole)
                    .place
            });
            let outcome = in_own_scope(check, hole, |check, own| {
                run(check, own, goal, at, When::Quietly, given)
            })??;
            Ok::<_, luminus_checker_state::checker::Stop>((outcome, typed))
        })();
        Ok(match made.none_where_made_since(older) {
            Ok(Some((Outcome::Solved, typed))) => {
                match check.typing().value(&typed).refused_as_none()? {
                    Some(value) => Tried::Kept(value),
                    None => Tried::GivenUp(Unanswered::NoAnswer),
                }
            }
            Ok(Some((Outcome::Failed(Failure::Refuted(refutation)), _))) => {
                Tried::GivenUp(Unanswered::Refuted(kept(check, refutation)))
            }
            Ok(Some((Outcome::Failed(Failure::Stopped(budget)), _))) => {
                Tried::GivenUp(Unanswered::Stopped(budget))
            }
            Ok(Some((Outcome::Waits(on), _))) if on.index() < older => {
                return Err(luminus_checker_state::checker::waits(on));
            }
            // A bound passed is no answer: the limit refuses, where the
            // goal was asked (`language/errors.md`, Limits).
            Err(Stop::Refusal(refused))
                if matches!(
                    refused.refusal(),
                    luminus_checker_state::checker::Rejection::Wrong(luminus_rules::Wrong::Bound(
                        _
                    ))
                ) =>
            {
                return Err(Stop::Refusal(refused));
            }
            // A wait on an unknown the attempt made waits on nothing that
            // outlives it.
            Ok(Some((Outcome::Waits(_) | Outcome::Open, _)) | None) | Err(Stop::Refusal(_)) => {
                Tried::GivenUp(Unanswered::NoAnswer)
            }
            Err(stop) => return Err(stop),
        })
    })?;
    Ok(match tried {
        Tried::Kept(value) => Quietly::Proved(value),
        Tried::GivenUp(Unanswered::Refuted(kept)) => Quietly::Refuted(kept),
        Tried::GivenUp(Unanswered::Stopped(budget)) => Quietly::Stopped(budget),
        Tried::GivenUp(Unanswered::NoAnswer) => Quietly::NoAnswer,
    })
}

/// A hole only a contradiction in scope decides, decided where the walk
/// stands: a body left empty where a value is expected
/// (`language/syntax.md`, A branch that contradicts). Whether it is.
// tidy(decides in_own_scope): a hole only a contradiction decides, asked where it was made
pub fn contradicted(
    check: &mut Searching<'_, '_>,
    hole: Unknown,
    goal: Value,
    at: impl Where,
) -> Stopping<bool> {
    let at = at.place(&check.checker.here);
    in_own_scope(check, hole, |check, own| {
        let goal = Goal::opened(
            own,
            check.typing().as_type(goal)?,
            Vec::new(),
            at,
            None,
            Aside::None,
        );
        searching(check, |check| {
            Ok(match by_contradiction(check, &goal)? {
                Some(proof) => {
                    matches!(
                        written(check.checker, &goal, &proof, When::Quietly)?,
                        Written::Done
                    )
                }
                None => false,
            })
        })
    })?
}

/// Asks the goal, writes its proof, and keeps a wait or reports a failure
/// as `when` says. A goal of the scope, its hypotheses not given, is
/// first looked up among the goals proved before by the number of its
/// shape, and a proof kept there, where its refinement is in force and
/// its scope begins this one, is given to the hole, judged where it
/// stands; one proved here is kept so (`luminus_checker_goals`,
/// `proofs_kept.rs`). Under `Shortcuts::kept` off, each is decided.
fn run(
    check: &mut Searching<'_, '_>,
    own: &Own,
    whole: Value,
    at: Place,
    when: When,
    given: Option<Given>,
) -> Stopping<Outcome> {
    let kept = given.is_none() && check.checker.rules.limits().tuning.shortcuts.kept;
    let shape = match kept {
        true => Some(check.checker.rules.converting().goal_shape_number(whole)?),
        false => None,
    };
    if let Some(shape) = shape
        && let Some((proof, under, scope)) = check.searching.proof_of_shape(shape)
        && check.checker.rules.converting().in_force(under)
        && luminus_checker_asking::unify::scope_begins_with(&mut check.asking(), own, scope)?
        && given_kept(check.checker, own, proof)?
    {
        return Ok(Outcome::Solved);
    }
    let start = check.checker.rules.converting().reading_starts();
    let outcome = searching(check, |check| {
        asked_and_written(check, own, whole, at, when, given)
    })?;
    if let (Some(shape), Outcome::Solved) = (shape, &outcome) {
        let under = match check.checker.rules.converting().read_under(start) {
            luminus_rules::ReadUnder::Nothing => Some(None),
            luminus_rules::ReadUnder::Refinement(refinement) => Some(Some(refinement)),
            luminus_rules::ReadUnder::Ended => None,
        };
        if let Some(under) = under {
            let proof = check
                .checker
                .rules
                .writing()
                .unknown_read_here(own.unknown())?;
            let proof = check.checker.rules.converting().force(proof)?;
            let scope = luminus_checker_asking::unify::scope_entered(&mut check.asking(), own)?;
            check.searching.keep_proof(shape, proof, under, scope);
        }
    }
    Ok(outcome)
}

/// Gives the hole a proof kept for its goal (`run`): written as any
/// proof is, and checked against the hole's type where the hole stands.
/// What the rules refuse of it is no answer, and the goal is decided as
/// if nothing were kept. Whether it was given.
// tidy(drops_error): a kept proof the rules refuse at a hole is no answer: the goal is decided again
fn given_kept(check: &mut Checker<'_>, own: &Own, proof: Value) -> Stopping<bool> {
    let written =
        check
            .rules
            .writing()
            .solve_proof(own.unknown(), &[], &[], &ProofPart::Value(proof));
    Ok(match written {
        Ok(Ok(())) => true,
        Err(luminus_rules::Refusal::Wrong(luminus_rules::Wrong::Bound(bound))) => {
            return Err(luminus_rules::Wrong::Bound(bound).into());
        }
        Ok(Err(_)) | Err(_) => false,
    })
}

/// Runs `ask` within the budgets of the question in work, made here
/// where none is: what a search may spend is one budget for the
/// outermost goal and every goal asked while it is. The one maker of
/// the budget (`budget`). The hypotheses its goals read go with the
/// outermost question (`SearchKept::question_ends`).
// tidy(decides question_budget): the one maker of the budget of the question in work
fn searching<'s, L: luminus_checker_goals::view::HoldsSearching<'s>, T>(
    check: &mut L,
    ask: impl FnOnce(&mut L) -> T,
) -> T {
    let searching = check.searching();
    let budget = searching.searching.question_budget().is_none().then(|| {
        let limits = searching.checker.rules.limits();
        luminus_checker_goals::view::BudgetOfTheQuestion(Some(
            luminus_checker_goals::view::QuestionBudget::new(limits.splits, limits.operations),
        ))
    });
    let outermost = budget.is_some();
    let asked = luminus_structures::setting::with(check, budget, ask);
    if outermost {
        check.searching().searching.question_ends();
    }
    asked
}

/// `run`, within the budget of cases it set.
// tidy(waits carried): keeps: a goal that waits is kept on the unknown it waits on (`waits`)
fn asked_and_written(
    check: &mut Searching<'_, '_>,
    own: &Own,
    whole: Value,
    at: Place,
    when: When,
    given: Option<Given>,
) -> Stopping<Outcome> {
    let mut aside = Aside::None;
    loop {
        let opened = opened(check, own, whole, at, given.clone(), aside)?;
        let (goal, decider) = match opened {
            Opened::Goal(goal, decider) => (goal, decider),
            Opened::Waits(on) => {
                if when == When::Last {
                    // Nothing will solve it: a contradiction in scope may
                    // still decide the hole.
                    let goal = Goal::opened(
                        own,
                        check.typing().as_type(whole)?,
                        Vec::new(),
                        at,
                        given.clone(),
                        aside,
                    );
                    if let Some(proof) = by_contradiction(check, &goal)?
                        && let Written::Done = written(check.checker, &goal, &proof, when)?
                    {
                        return Ok(Outcome::Solved);
                    }
                    return Ok(Outcome::Open);
                }
                return Ok(waits(check.searching, own, when, given.as_deref(), on));
            }
        };
        let Asked { answer, of_head } = proved(check, &goal, decider, when)?;
        let answer = match answer {
            Answer::Proved(proof) => match written(check.checker, &goal, &proof, when)? {
                Written::Done => return Ok(Outcome::Solved),
                Written::Occurs if aside == Aside::None => {
                    aside = match when {
                        When::Statement => Aside::Holds,
                        When::Last | When::Quietly => Aside::HoldsOrMay,
                    };
                    continue;
                }
                Written::Occurs | Written::Refused => of_head.unwrap_or(Answer::NotMine),
                Written::Waits(on) => Answer::Waits(on),
            },
            other @ (Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => other,
        };
        return match answer {
            Answer::Proved(_) | Answer::NotMine => Ok(Outcome::Open),
            Answer::Waits(on) => {
                let scope = goal.scope(check)?;
                Ok(waits(check.searching, own, when, Some(&scope), on))
            }
            Answer::Fails(failure) => {
                if when == When::Quietly {
                    return Ok(Outcome::Failed(failure));
                }
                Err(reported(check, own.unknown(), at, failure))
            }
        };
    }
}

/// What the driver found of a goal: the answer, and where the proof is
/// not the decider's of the head, what that decider answered.
pub(crate) struct Asked {
    pub(crate) answer: Answer,
    of_head: Option<Answer>,
}

/// A goal asked, its proof as parts and nothing written: the decider of
/// its head; where that does not prove it, a contradiction in scope
/// (`language/proofs.md`, Contradiction); and then cases (`cases.rs`).
/// A branch of a proof by cases asks its goal here again. One level of
/// the search: the answers of conditions found in it are read by its
/// parts and branches (`conditions_kept.rs`).
// tidy(waits carried): passes: a wait passes up unchanged
pub(crate) fn proved(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    decider: Option<(Role, Decider)>,
    when: When,
) -> Stopping<Asked> {
    luminus_checker_goals::view::level(check, |check| {
        let start = check.checker.rules.converting().reading_starts();
        let mut asked = proved_from(check, goal, decider, when, start)?;
        // A refutation at a value stuck on a member that failed rests on
        // its error.
        if let Answer::Fails(Failure::Refuted(refutation)) = &mut asked.answer {
            let mut converting = check.checker.rules.converting();
            refutation.rests_on_failure(|value| converting.stuck_on_failure(value));
        }
        Ok(match asked.answer {
            Answer::Fails(Failure::Refuted(_)) if when != When::Last => {
                match check
                    .checker
                    .rules
                    .converting()
                    .met_unsolved(start, Some(goal.hole()))
                {
                    Some(on) => Asked {
                        answer: Answer::Waits(on),
                        of_head: None,
                    },
                    None => asked,
                }
            }
            Answer::Proved(_) | Answer::Fails(_) | Answer::NotMine | Answer::Waits(_) => asked,
        })
    })
}

/// `proved`, its reading begun at `start`: a refutation found where what
/// was read since waits on an unknown not solved yet is no answer yet, so
/// it is not split by cases, and `proved` makes it the wait.
// tidy(waits carried): answers at the last: a goal no decider answers there is open; earlier a wait
// passes up
fn proved_from(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    decider: Option<(Role, Decider)>,
    when: When,
    start: luminus_rules::ReadingStart,
) -> Stopping<Asked> {
    let answer = asked(check, goal, decider)?;
    // The closure in work asks the arithmetic alone.
    let further = !check.searching.is_closing()
        && match answer {
            Answer::Fails(_) => true,
            Answer::NotMine | Answer::Waits(_) => when == When::Last,
            Answer::Proved(_) => false,
        };
    if !further {
        return Ok(Asked {
            answer,
            of_head: None,
        });
    }
    let empty_goal = matches!(decider, Some((Role::Empty, _)));
    if !empty_goal && let Some(proof) = by_contradiction(check, goal)? {
        return Ok(Asked {
            answer: Answer::Proved(proof),
            of_head: Some(answer),
        });
    }
    // A failure that read an unknown not solved yet is no answer yet:
    // the hole waits on it (`proved`), and is asked again once it is
    // solved. Cases are asked of an answer.
    if when != When::Last
        && check
            .checker
            .rules
            .converting()
            .met_unsolved(start, Some(goal.hole()))
            .is_some()
    {
        return Ok(Asked {
            answer,
            of_head: None,
        });
    }
    let (read, splits) = match &answer {
        Answer::Fails(Failure::Refuted(refutation)) => {
            let (read, splits) = refutation.read_and_splits();
            (read.to_vec(), splits.to_vec())
        }
        Answer::Proved(_) | Answer::Fails(_) | Answer::NotMine | Answer::Waits(_) => {
            (Vec::new(), Vec::new())
        }
    };
    // The head's refutation, which a split says in the case that fails
    // where a branch there answers nothing of its own (`cases.rs`).
    let (mut head, other) = match answer {
        Answer::Fails(Failure::Refuted(refutation)) => (Some(refutation), None),
        other @ (Answer::Proved(_) | Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => {
            (None, Some(other))
        }
    };
    let split = crate::cases::split(check, goal, when, &read, &splits, &mut head)?;
    let answer = match (head, other) {
        (Some(refutation), _) => Answer::Fails(Failure::Refuted(refutation)),
        (None, Some(other)) => other,
        // The split said the head's refutation in its case.
        (None, None) => Answer::NotMine,
    };
    Ok(match split {
        Some(proved @ Answer::Proved(_)) => Asked {
            answer: proved,
            of_head: Some(answer),
        },
        Some(stopped @ Answer::Fails(Failure::Stopped(_))) => Asked {
            answer: stopped,
            of_head: None,
        },
        // A branch not proved fails the goal, in the case it names: a
        // split answers a branch refuted at closed numbers
        // (`Answer::of_branch`), or the head's refutation in the case
        // of a decision whose branch was refuted at atoms; any other
        // answer it gives is no answer, where the head's is said.
        Some(Answer::Fails(Failure::Refuted(branch))) => Asked {
            answer: Answer::Fails(Failure::Refuted(branch)),
            of_head: None,
        },
        _ => Asked {
            answer,
            of_head: None,
        },
    })
}

/// The goal a type reaches at its head, read a step at a time, and the
/// decider of that head: for a branch of a proof by cases, whose goal
/// computes further under what the branch learned. A function type is
/// no goal there. The goal is asked to be a type (`Check::as_type`).
pub(crate) fn at_head(
    check: &mut Searching<'_, '_>,
    type_: Value,
) -> Stopping<(Expected, Option<Played>)> {
    let (goal, decider) = head_of_goal(check, type_)?;
    Ok((check.typing().as_type(goal)?, decider))
}

fn head_of_goal(check: &mut Searching<'_, '_>, type_: Value) -> Stopping<(Value, Option<Played>)> {
    let read = check.read_goal_head(
        type_,
        &mut |_, _| Ok::<_, Stop>(None),
        &mut |check: &mut Searching<'_, '_>, head| played_at(check.checker(), head),
    )?;
    Ok(match read {
        GoalHead::Stopped(decider, forced) => (forced, Some(decider)),
        GoalHead::Waits(_) | GoalHead::Result(_) => (type_, None),
    })
}

/// The contradiction asked of a goal: where the hypotheses prove `Empty`,
/// the `match` with no branch on that proof, at the goal.
fn by_contradiction(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Option<Proof>> {
    // Asked of a goal of another form, a refutation splits no case: a
    // proof by cases is the driver's, once (`cases.rs`).
    let Answer::Proved(proof) = refuted(check, goal)? else {
        return Ok(None);
    };
    Ok(Some(Proof {
        steps: proof.steps,
        result: ProofPart::NoBranch {
            scrutinee: Box::new(proof.result),
            motive: Box::new(ProofPart::Value(goal.type_())),
        },
    }))
}

/// A goal opened: its binders, and the decider of its head. Its wait, a
/// goal whose head is an unknown not solved yet, is a step of the one
/// driver, which reads it alone: where the definition ends it still asks
/// a contradiction in scope, and elsewhere it is the hole's outcome
/// (`Outcome::Waits`).
// tidy(keeps_wait): a step of the one driver, whose wait becomes the hole's outcome
enum Opened<'g> {
    Goal(Goal<'g>, Option<(Role, Decider)>),
    /// The goal is an unknown not solved yet.
    Waits(Unknown),
}

/// Opens a goal: each function type on the way to its head is opened,
/// its binders new variables, and its head read a step at a time until a
/// role with a decider is met. Where none is, the goal is the result of
/// the last function type opened, and no decider is named.
// tidy(waits carried): answers for good: a head that waits on the goal's own hole opens nothing;
// another passes
fn opened<'g>(
    check: &mut Searching<'_, '_>,
    own: &'g Own,
    whole: Value,
    at: Place,
    given: Option<Given>,
    aside: Aside,
) -> Stopping<Opened<'g>> {
    let mut parameters = Vec::new();
    let mut result = whole;
    let read = check.read_goal_head(
        whole,
        &mut |check, function| {
            let mut telescope = check.checker.rules.converting().telescope(function)?;
            let signs = check.checker.rules.converting().signature(&telescope)?;
            let mut binders = Vec::with_capacity(telescope.count() as usize);
            for position in 0..telescope.count() as usize {
                let type_ = check.checker.rules.converting().parameter(&telescope)?;
                let local = check.checker.rules.writing().proof_binder(type_);
                luminus_checker_asking::unify::give_fitted(
                    &mut check.asking(),
                    &mut telescope,
                    Value::local(local),
                )?;
                let mark = signs.get(position).and_then(|sign| sign.mark);
                binders.push((local, type_, mark));
            }
            // A function type to a function type is a function to a
            // function: each its own run of binders.
            parameters.push(binders);
            result = check.checker.rules.converting().result(&telescope)?;
            Ok::<_, Stop>(Some(result))
        },
        &mut |check: &mut Searching<'_, '_>, head| played_at(check.checker(), head),
    )?;
    let found = match read {
        GoalHead::Stopped(decider, at_head) => Some((decider, at_head)),
        GoalHead::Waits(unknown) if unknown != own.unknown() => return Ok(Opened::Waits(unknown)),
        GoalHead::Waits(_) => None,
        GoalHead::Result(_) => None,
    };
    let (type_, decider) = match found {
        Some((decider, at_head)) => (at_head, Some(decider)),
        None => (result, None),
    };
    Ok(Opened::Goal(
        Goal::opened(
            own,
            check.typing().as_type(type_)?,
            parameters,
            at,
            given,
            aside,
        ),
        decider,
    ))
}

/// The answer of the decider of the head, or where there is none, of the
/// arithmetic, then of one constructor, then of a disjunction; where none
/// takes the goal, of a hypothesis of its type; and where none proves
/// it, of the rules of the head.
// tidy(waits carried): passes: a wait passes up unchanged
fn asked(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    decider: Option<(Role, Decider)>,
) -> Stopping<Answer> {
    let answer = match decider {
        Some((_, decider)) => decider(check, goal)?,
        None => match luminus_checker_theories::decided::arithmetic(check, goal)? {
            Answer::NotMine => match one_constructor(check, goal)? {
                Answer::NotMine => {
                    luminus_checker_propositions::disjunction::disjunction(check, goal)?
                }
                answer @ (Answer::Proved(_) | Answer::Fails(_) | Answer::Waits(_)) => answer,
            },
            answer @ (Answer::Proved(_) | Answer::Fails(_) | Answer::Waits(_)) => answer,
        },
    };
    if !matches!(answer, Answer::Fails(Failure::Refuted(_)) | Answer::NotMine) {
        return Ok(answer);
    }
    // A goal no procedure takes, looked for in scope, is a hypothesis of
    // its type where one is (syntax.md, A proposition left out): a part, a
    // condition of a rule among them, is answered as a hole of the
    // statement is by the stage of a proposition left out. A procedure
    // reads the hypotheses itself, each in its own way: the arithmetic and
    // the closure read every one, and a decider of a goal form asks this
    // of its goal first (`Goal::hypothesis_of`).
    if matches!(answer, Answer::NotMine)
        && check
            .checker
            .rules
            .converting()
            .found_in_scope(goal.type_())
            .refused_as_none()?
            == Some(true)
        && let Some(proof) = goal.hypothesis_of(check, goal.type_())?
    {
        return Ok(Answer::Proved(Proof::value(proof)));
    }
    // Where the head does not prove the goal, the rules the library
    // states of it.
    Ok(
        match luminus_checker_theories::conditional::by_rules(check, goal)? {
            Ok(proof) => Answer::Proved(proof),
            Err(undecided) if undecided.is_empty() => answer,
            Err(undecided) => {
                let splits = undecided.into_iter().map(Split::Condition);
                match answer {
                    Answer::Fails(Failure::Refuted(mut refutation)) => {
                        refutation.add_splits(splits);
                        Answer::Fails(Failure::Refuted(refutation))
                    }
                    other @ (Answer::Proved(_)
                    | Answer::Fails(_)
                    | Answer::NotMine
                    | Answer::Waits(_)) => other,
                }
            }
        },
    )
}

/// What writing a proof did. Its wait, a proof that may come to hold
/// the hole, is a step of the one driver, which makes it the hole's
/// answer (`Answer::Waits`) and weighs it as it does a decider's.
// tidy(keeps_wait): a step of the one driver, whose wait becomes the hole's outcome
enum Written {
    Done,
    /// The proof would hold the hole itself.
    Occurs,
    /// It reads this unknown, not solved yet.
    Waits(Unknown),
    /// The rules refuse it where the hole stands.
    Refused,
}

/// Writes a proof as the solution of the hole, under the binders opened.
/// A proof that names a value which holds the hole would hold itself, and
/// one that names a value which may come to hold it reads an unknown not
/// fixed yet, so it waits on it (`language/syntax.md`, Unification), but
/// at the end of the definition, where nothing more is solved. O(the
/// proof).
// tidy(waits carried): answers at the last: an occurrence that may go is refused there; earlier the
// wait passes up
fn written(
    check: &mut Checker<'_>,
    goal: &Goal<'_>,
    proof: &Proof,
    when: When,
) -> Stopping<Written> {
    let hole = goal.hole();
    let mut values = Vec::new();
    for step in &proof.steps {
        mentioned(&step.type_, &mut values);
        mentioned(&step.value, &mut values);
    }
    mentioned(&proof.result, &mut values);
    for value in values {
        match danger(&mut check.rules, value, hole)? {
            Danger::Holds => return Ok(Written::Occurs),
            Danger::May(on) if when != When::Last => return Ok(Written::Waits(on)),
            Danger::May(_) => return Ok(Written::Occurs),
            Danger::None => {}
        }
    }
    // A proof whose writing waits, on an unknown other than the hole,
    // waits on it as the hole does.
    match Waited::keeping(check.rules.writing().solve_proof(
        hole,
        goal.binders_opened(),
        &proof.steps,
        &proof.result,
    )) {
        Ok(AnswerOrWait::Answer(escaped)) => match escaped.keeping() {
            Ok(AnswerOrWait::Answer(())) => Ok(Written::Done),
            Err(Unwritten::Occurs) => Ok(Written::Occurs),
            Ok(AnswerOrWait::Waits(on)) if on != hole => Ok(Written::Waits(on)),
            Ok(AnswerOrWait::Waits(_)) | Err(_) => Ok(Written::Refused),
        },
        Ok(AnswerOrWait::Waits(on)) if on != hole => Ok(Written::Waits(on)),
        Ok(AnswerOrWait::Waits(_)) => Ok(Written::Refused),
        Err(refused) => Err(blame(check, refused.into(), goal.at())),
    }
}

/// The values a part of a proof names, as written: a hypothesis, a
/// member, a type. O(the part).
// tidy(ends): a part of a proof as written, a tree
fn mentioned(part: &ProofPart, values: &mut Vec<Value>) {
    let mut work = vec![part];
    while let Some(part) = work.pop() {
        match part {
            ProofPart::Value(value) => values.push(*value),
            ProofPart::Step(_) => {}
            ProofPart::Apply(callee, arguments) => {
                work.push(callee);
                work.extend(arguments);
            }
            ProofPart::Field(of, _) => work.push(of),
            ProofPart::Function { binders, body, .. } => {
                work.extend(binders.iter().map(|(_, type_, _)| type_));
                work.push(body);
            }
            ProofPart::FunctionType { binders, result } => {
                work.extend(binders.iter().map(|(_, type_, _)| type_));
                work.push(result);
            }
            ProofPart::Tuple(fields) => work.extend(fields),
            ProofPart::TupleType { binders } => {
                work.extend(binders.iter().map(|(_, type_, _)| type_));
            }
            ProofPart::Decided(decided) => {
                values.push(decided.goal.goal());
                values.extend(decided.goal.applied());
                values.extend(&decided.hypotheses);
            }
            ProofPart::Cast {
                from,
                to,
                proof,
                value,
            } => work.extend([&**from, &**to, &**proof, &**value]),
            ProofPart::NoBranch { scrutinee, motive } => {
                work.push(scrutinee);
                work.push(motive);
            }
            ProofPart::Sequence { steps, result } => {
                for step in steps {
                    work.push(&step.type_);
                    work.push(&step.value);
                }
                work.push(result);
            }
            ProofPart::Cases {
                motive,
                branches,
                over,
                ..
            } => {
                work.push(motive);
                if let Some(over) = over {
                    values.push(over.value);
                    work.extend(over.binders.iter().map(|(_, type_, _)| type_));
                    work.extend(&over.arguments);
                }
                for case in branches {
                    for step in &case.steps {
                        work.push(&step.type_);
                        work.push(&step.value);
                    }
                    work.push(&case.result);
                }
            }
        }
    }
}

/// A hole that waits on an unknown where `when` waits, keeping the
/// hypotheses of its scope where it waited first; the driver of stages
/// keeps the wait (`luminus_checker_tokens`, `stages.rs`, `stages`).
// tidy(waits carried): keeps: the maker of the search's wait, kept on the unknown
fn waits(
    searching: &mut luminus_checker_goals::view::SearchKept,
    own: &Own,
    when: When,
    scope: Option<&[(Value, Value)]>,
    on: Unknown,
) -> Outcome {
    if when == When::Statement
        && on != own.unknown()
        && let Some(scope) = scope
    {
        searching.keep_hypotheses(own.unknown(), scope);
    }
    Outcome::Waits(on)
}

/// The way back up from a decider, set where the search's part is made
/// (`goal.rs`, `DriverAbove`).
const DRIVER_ABOVE: DriverAbove = DriverAbove {
    part,
    from_hypotheses,
};

/// What the search keeps over a block, empty, with the way back up from
/// a decider to this driver.
pub fn search_kept() -> SearchKept {
    SearchKept::with_driver_above(DRIVER_ABOVE)
}

/// A part of a goal, `type_`, under what `within` holds: the goal its
/// head reaches, a branch of `goal`, and the decider of that head, asked
/// of the whole driver (`proved`) or of the procedures alone (`asked`).
/// A decider reaches it through the goal (`Goal::part`).
fn part(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    type_: Value,
    within: Within,
    whole: Whole,
) -> Stopping<Answer> {
    let (at_head, decider) = at_head(check, type_)?;
    let part = goal.branch(at_head, within);
    Ok(match whole {
        Whole::Driver => proved(check, &part, decider, When::Quietly)?.answer,
        Whole::Procedures => asked(check, &part, decider)?,
    })
}

/// Decides a goal of arithmetic from hypotheses, quietly: what the
/// closure of decided equality asks of two numbers (`equality/exchange.rs`,
/// `numbers_equal`).
// tidy(decides quietly): the closure of decided equality asks the arithmetic with its hypotheses
// given, and reads no scope
fn from_hypotheses(
    check: &mut Searching<'_, '_>,
    goal: Value,
    hypotheses: &[(Value, Value)],
) -> Stopping<Quietly> {
    // The closure keeps only a proof: no message is made of a failure.
    quietly(check, goal, None, Some(hypotheses), |_, _| ())
}
