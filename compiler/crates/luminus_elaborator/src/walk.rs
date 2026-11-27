//! A part of the source whose walk waits on an unknown.
//!
//! Some steps of the walk read the head of a type: a lambda, a
//! constructor and a tuple read the type expected of them, a field, a
//! call and a `match` read the type of the value they take, and an order
//! reads the type of its operands where none is known. Where that
//! head is an unknown the step cannot go on, and nothing is wrong: a later
//! argument, or the type expected of the call, may solve it. The step is
//! then kept as a `Walk`, and an unknown stands for its term, so that
//! everything after it goes on.
//!
//! A step waits before its rule begins, never inside it: a rule is a
//! function on the thread's stack, and by the time it meets an unknown it
//! cannot read it has written terms, counted uses and solved unknowns.
//! So each step that can meet one asks first for the head it reads
//! (`Check::waits_on`), as `match_on` asks the type of its scrutinee and
//! the head of its value.
//!
//! A walk holds the step with the parts already walked, and where it
//! stood: the scope, the environment, and the place in the log of the
//! count of uses (`luminus_kernel`, `count.rs`). Taking it up goes on from
//! the step, so no part is walked twice and no use is counted twice; its
//! term is the solution of the unknown that stood for it. A step that
//! still waits when it is taken up is kept again, on the unknown it now
//! waits on, and the first unknown is solved to the second. A comparison
//! may have solved the unknown that stood for the term while the step
//! waited: the term is then that value, so the two are compared, as
//! Agda makes the term checked equal to the meta of the problem taken up
//! and the zoo's `retryCheck` unifies them (`solved_meanwhile`).
//!
//! A walk hangs on the list of the unknown it waits on, as a comparison
//! that waits does (`unify.rs`), so solving an unknown wakes what waits on
//! it and nothing else. This is the blocked problem of Agda
//! (`postponeTypeCheckingProblem` in `TypeChecking/MetaVars.hs`: a closure
//! of the problem, a blocker, and an unknown for the term) and of
//! Kovács's elaboration-zoo (`06-first-class-poly`, `retryCheck`), with
//! the list of an attributed variable in place of a scan of what sleeps.
//! Lean 4 keeps the syntax and elaborates it again from its start
//! (`resumePostponed` in `Elab/SyntheticMVars.lean`), which here would
//! walk and count a part twice.
//!
//! A call or a `match` that waits where code runs may give a new value
//! once it is walked, and terms are written around where it stood
//! meanwhile. So a statement is reserved in front of the statement in
//! work when it is kept (`front::reserved`, `Check::reserve`), and the
//! part is the name of that statement: what the name is, a binding of
//! the part or a new value, is decided when the walk is taken up, and
//! nothing can have opened the value of an unknown that has none.
//!
//! A walk is taken up only between comparisons, never inside one that may
//! be given up, so nothing undoes a walk.
//!
//! Time: O(1) to keep a walk, O(1) to wake it, and to take it up the
//! binders between the scope it stood in and the scope it is taken up
//! from (`Elaboration::move_to`), nothing where it stood in a scope still
//! open around that one. Space: one entry for each walk kept.

use luminus_diagnostics::{Code, Message};
use luminus_kernel::{Comparison, Conversion, Expected, Later, Subject, Typed, Value};
use luminus_syntax::{Children, Expression, Node, Token};
use luminus_terms::{Read as _, Unknown};

use crate::elaboration::{Elab, Elaborator, Stop, blame};
use crate::expression::{call, check_against, checked, match_on, project};
use crate::names::At;
use crate::tuples::tuple_of_its_fields;
use crate::unknowns::{Purpose, Waiting, Waits};

/// A step of the walk that reads the head of a type, with what it was
/// given.
pub(crate) enum Step<'s> {
    /// An expression against the type expected of it.
    Check { node: Node, expected: Expected },
    /// A field of a value that is walked.
    Project {
        value: Typed,
        subject: Subject,
        name: Token,
    },
    /// A call of a function that is walked.
    Call {
        node: Node,
        function: Typed,
        subject: Subject,
        entries: Children<'s>,
    },
    /// A `match` on a scrutinee that is walked: its term, its type and
    /// its value.
    Match {
        node: Node,
        scrutinee: Node,
        branches: Children<'s>,
        value: (Typed, Value),
        expected: Expected,
    },
    /// An end of a `match` whose ends meet, which gives its value or its
    /// tuple once the meeting is decided (`meetings.rs`).
    Meet {
        node: Node,
        given: crate::meetings::Given,
        expected: Expected,
    },
    /// A token of the scope around a lambda, read through its
    /// environment once the type of the environment is solved: the field
    /// of the environment binder, and how a message names the token
    /// (`environment.rs`).
    Kept {
        binder: luminus_kernel::Local,
        field: u32,
        text: String,
    },
    /// A comparison of two operands walked, one of a type that waits
    /// (`operators.rs`, `compared`).
    Compare {
        node: Node,
        relation: crate::operators::Relation,
        spelling: crate::operators::Spelling<'s>,
        operands: [crate::expression::Operand; 2],
        proposition: bool,
        expected: Expected,
    },
}

/// A step that waits. It is taken up where its placeholder was made.
pub(crate) struct Walk<'s> {
    step: Step<'s>,
    /// The unknown that stands for its term: its type is the entry's.
    placeholder: Unknown,
    later: Later,
    /// The statement whose value it stood in; none at the top of a
    /// definition.
    statement: Option<u32>,
    /// The statement reserved in front of that one, which the step
    /// fills where it may give a new value (`front::reserved`).
    reservation: Option<crate::front::Reservation>,
}

/// Keeps a step until `on` is solved. The answer is the term that stands
/// for the step and its type: `type_`, or an unknown where the step finds
/// its type. O(1).
pub(crate) fn postpone<'s>(
    check: &mut Elaborator<'s>,
    step: Step<'s>,
    type_: Option<Expected>,
    on: Unknown,
    at: At,
) -> Elab<Typed> {
    let began = check.began();
    let later = crate::tokens::index::later(check);
    let run = &mut check.elaboration;
    let place = run.place(at);
    let asked = match type_ {
        Some(type_) => type_,
        None => {
            let typed = crate::expression::unknown_type(check, at)?;
            check.as_expected(&typed)?
        }
    };
    let (placeholder, typed) = crate::expression::unknown_at(check, asked, at, Purpose::Part)?;
    // The walk goes on where its placeholder was made, without the name
    // reserved for it.
    // A call or a `match` may give a new value once it is walked: a
    // statement is reserved in front of the one in work, and the part
    // is its name.
    let (typed, reservation) = match &step {
        Step::Call { node, .. } | Step::Match { node, .. } => {
            let text = crate::front::as_written(check.elaboration.statement, *node);
            match crate::front::reserved(check, (text, Some(*node)), &began, &typed)? {
                Some((name, reservation)) => (name, Some(reservation)),
                None => (typed, None),
            }
        }
        Step::Kept { text, .. } => {
            match crate::front::reserved(check, (text.clone(), None), &began, &typed)? {
                Some((name, reservation)) => (name, Some(reservation)),
                None => (typed, None),
            }
        }
        Step::Check { .. } | Step::Project { .. } | Step::Meet { .. } | Step::Compare { .. } => {
            (typed, None)
        }
    };
    let run = &mut check.elaboration;
    let walk = Walk {
        step,
        placeholder,
        later,
        statement: run
            .context
            .last::<crate::context::OpenStatement>()
            .map(|open| open.0),
        reservation,
    };
    let refined = check.refinement();
    crate::elaboration::unknowns(check).wait_walk(
        on,
        Waiting::new(Waits::Walk(Box::new(walk)), place, refined),
    );
    Ok(typed)
}

/// Takes up a walk that was woken: its step goes on where it stood, and
/// its term solves the unknown that stood for it, and then what that
/// wakes (`unify::drain`). `forced` says the end of its statement came,
/// and a step that can choose for itself does.
pub(crate) fn take_up(check: &mut Elaborator<'_>, kept: u32, forced: bool) -> Elab<()> {
    take_up_alone(check, kept, forced)?;
    crate::unify::drain(check)
}

/// Takes up a walk that was woken, as `take_up`, and leaves what it woke
/// to whoever drains: the loop of `unify::drain_since` goes on from it.
pub(crate) fn take_up_alone(check: &mut Elaborator<'_>, kept: u32, forced: bool) -> Elab<()> {
    let standing_of =
        |check: &mut Elaborator<'_>, unknown| crate::elaboration::standing_of(check, unknown);
    let waiting = crate::elaboration::unknowns(check).step_mut(kept);
    if !matches!(waiting.what, Waits::Walk(_)) {
        return Ok(());
    }
    let Waits::Walk(walk) = std::mem::replace(&mut waiting.what, Waits::Done) else {
        return Ok(());
    };
    let walk = *walk;
    let at = waiting.place.at;
    let refined = waiting.refined;

    let standing = standing_of(check, walk.placeholder);
    let depth = check.writer().unknown_depth(walk.placeholder);
    let there = crate::elaboration::Surroundings {
        standing,
        depth,
        parts: crate::elaboration::Parts::Kept,
    };
    // Terms were written around where the walk stood: nothing is bound
    // in front from it. What the branches around it learned is in force
    // again.
    let (outcome, raised) = crate::elaboration::elsewhere(check, there, |check| {
        let under = crate::elaboration::stand_under(check, refined);
        let resumed = check.resume(&walk.later, walk.step, |check, step| {
            let around = check.raised();
            let outcome = crate::front::closed(check, |check| step.go_on(check, forced))
                .map(|typed| check.taken_up(typed));
            let members = check.undecided_since(around).to_vec();
            (outcome, members)
        });
        crate::elaboration::stand_under(check, under);
        resumed
    });
    let (outcome, members) = outcome;

    let typed = outcome.map_err(|stop| blame(check, stop, at))?;
    // What a statement reserved in front binds is decided now: its
    // sequence, and the functions around it, leaned on it until then.
    let reserved = walk.reservation.is_some();
    if let Some(reservation) = walk.reservation {
        crate::front::settle(check, reservation, (raised, members))?;
    }
    if !reserved && raised != luminus_kernel::Verdict::Term {
        // The call gives a new value: the statement that binds it must
        // know before its name is bound.
        if walk.statement.is_some()
            && check
                .elaboration
                .context
                .last::<crate::context::OpenStatement>()
                .map(|open| open.0)
                == walk.statement
        {
            check.gives_new_value();
        } else if walk.statement.is_some() {
            return Err(check.elaboration.error_found_by(
                Code::CannotInfer,
                "syntax.md#application",
                at,
                Message::new(
                    "the type of what is called here was not known when its statement ended, and the call takes or gives a value used once: write the type",
                ),
            ));
        }
    }
    // The part is written where the walk stood, under what its branches
    // learned: a function or a tuple is bound with its type, written
    // there (`luminus_kernel`, `fill_unknown`), and its type is fitted to
    // the placeholder's, as the step that waited would have.
    let under = crate::elaboration::stand_under(check, refined);
    let filled = if check.writer().solution(walk.placeholder).is_some() {
        solved_meanwhile(check, walk.placeholder, typed, at)
    } else {
        check
            .fill_unknown(walk.placeholder, typed)
            .map_err(Stop::Refusal)
            .and_then(|fitted| crate::unify::fitted_at(check, fitted, at))
    };
    crate::elaboration::stand_under(check, under);
    filled
}

/// The part a walk gave, where a comparison solved the unknown that
/// stood for it while the step waited: the part is of the unknown's type
/// (`unify::fits`), and is its value, what either comparison leaves
/// blocked kept to be asked again. The part's events stand where the walk stood
/// (`Check::taken_up`), and its term is the unknown's value, so the part
/// itself is given up. O(the two comparisons).
fn solved_meanwhile(
    check: &mut Elaborator<'_>,
    placeholder: Unknown,
    typed: Typed,
    at: At,
) -> Elab<()> {
    let (Some(type_), Some(environment), Some(solution)) = (
        check.entry_type(placeholder),
        check.entry_environment(placeholder),
        check.writer().solution(placeholder),
    ) else {
        return Err(Stop::Refusal(luminus_kernel::Wrong::Malformed.into()));
    };
    crate::unify::fits(check, typed.type_(), type_, at)?;
    let found = check.value(&typed)?;
    check.given_up(typed);
    let expected = check.evaluate(solution, environment)?;
    let answer = match check.conversion(found, expected)? {
        Conversion::Blocked(blocked) => {
            crate::unify::undecided(check, blocked, Some(Comparison { found, expected }))?
        }
        answer => answer,
    };
    match answer {
        Conversion::Equal => Ok(()),
        _ => Err(crate::printer::mismatch(
            check,
            found,
            expected,
            "theory.md#conversion-and-equality",
            at,
        )),
    }
}

impl<'s> Step<'s> {
    /// Goes on with the step: its part, of the type it finds where it
    /// was given none.
    fn go_on(self, check: &mut Elaborator<'s>, forced: bool) -> Elab<Typed> {
        match self {
            Self::Check { node, expected } => {
                let statement = check.elaboration.statement;
                if let (true, Expression::Tuple { entries }) = (forced, statement.expression(node))
                    && check.waits_on(expected.type_())?.is_some()
                {
                    // A tuple with no type to take makes its own.
                    let typed = tuple_of_its_fields(check, node, entries)?;
                    return checked(check, node, typed, expected);
                }
                // A lambda that waited for its statement is walked at its
                // end with what is left open (`functions.rs`).
                if let (true, Expression::Lambda { parameters, body }) =
                    (forced, statement.expression(node))
                    && check.waits_on(expected.type_())?.is_none()
                {
                    return crate::expression::walked_lambda(
                        check, node, parameters, body, expected,
                    );
                }
                if let (true, Expression::Number(token)) = (forced, statement.expression(node)) {
                    // A number whose type nothing gave is decided.
                    return crate::literals::number(check, node, token, Some(expected), true);
                }
                check_against(check, node, expected)
            }
            Self::Project {
                value,
                subject,
                name,
            } => project(check, value, subject, name),
            // The subject of the field is told before the binder is
            // walked, so the use is of that field alone.
            Self::Kept { binder, field, .. } => {
                let subject = check.subject();
                let whole = check.variable(luminus_kernel::Fresh::NEW, binder)?;
                Ok(check.projection(luminus_kernel::Fresh::NEW, whole, &subject, field)?)
            }
            Self::Call {
                node,
                function,
                subject,
                entries,
            } => call(check, node, function, subject, entries),
            Self::Match {
                node,
                scrutinee,
                branches,
                value,
                expected,
            } => match_on(check, node, scrutinee, branches, value, expected),
            Self::Meet {
                node,
                given,
                expected,
            } => crate::meetings::give(check, node, given, expected),
            Self::Compare {
                node,
                relation,
                spelling,
                operands,
                proposition,
                expected,
            } => {
                let typed = crate::operators::compared(
                    check,
                    node,
                    relation,
                    spelling,
                    operands,
                    proposition,
                    forced,
                )?;
                checked(check, node, typed, expected)
            }
        }
    }

    /// The part a step walks against the type expected of it, where it is
    /// one.
    pub(crate) fn checked_part(&self) -> Option<(Node, Expected)> {
        match self {
            Self::Check { node, expected } => Some((*node, *expected)),
            _ => None,
        }
    }
}

impl<'s> Step<'s> {
    /// Whether the step is a number that waits on the type expected of
    /// it: it is decided when its definition ends
    /// (`language/values.md`, Literals).
    pub(crate) fn is_number(&self, check: &Elaborator<'s>) -> bool {
        match self {
            Self::Check { node, .. } => matches!(
                check.elaboration.statement.expression(*node),
                Expression::Number(_)
            ),
            // A comparison of operands whose type nothing gave compares
            // numbers.
            Self::Compare { .. } => true,
            _ => false,
        }
    }
}

impl<'s> Walk<'s> {
    pub(crate) fn step(&self) -> &Step<'s> {
        &self.step
    }
}

/// Whether a part that waits chooses for itself where the end of its
/// statement comes: a tuple, which makes its own type, and a lambda whose
/// type is a function type by then, whose binders are of what is left
/// open (`functions.rs`).
pub(crate) fn chooses(
    check: &mut Elaborator<'_>,
    (node, expected): (Node, Expected),
) -> Elab<bool> {
    Ok(match check.elaboration.statement.expression(node) {
        Expression::Tuple { .. } => true,
        Expression::Lambda { .. } => check.waits_on(expected.type_())?.is_none(),
        _ => false,
    })
}
