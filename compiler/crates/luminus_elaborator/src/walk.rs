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
//! waits on, and the first unknown is solved to the second.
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
use luminus_kernel::{Expected, Later, Subject, Typed, Value};
use luminus_syntax::{Children, Expression, Node, Token};
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab, blame};
use crate::expression::{call, check_against, checked, match_on, project};
use crate::names::{At, Place};
use crate::tuples::tuple_of_its_fields;
use crate::unify::fits;
use crate::unknowns::{Purpose, Waiting, Waits};

/// A step of the walk that reads the head of a type, with what it was
/// given.
pub(crate) enum Step<'s> {
    /// An expression against the type expected of it.
    Check {
        node: Node,
        expected: Expected<Unknown>,
    },
    /// A field of a value that is walked.
    Project {
        value: Typed<Unknown>,
        subject: Subject,
        name: Token,
    },
    /// A call of a function that is walked.
    Call {
        node: Node,
        function: Typed<Unknown>,
        subject: Subject,
        entries: Children<'s>,
    },
    /// A `match` on a scrutinee that is walked: its term, its type and
    /// its value.
    Match {
        node: Node,
        scrutinee: Node,
        branches: Children<'s>,
        value: (Typed<Unknown>, Value<Unknown>),
        expected: Expected<Unknown>,
    },
    /// An end of a `match` whose ends meet, which gives its value or its
    /// tuple once the meeting is decided (`meetings.rs`).
    Meet {
        node: Node,
        given: crate::meetings::Given,
        expected: Expected<Unknown>,
    },
    /// A comparison of two operands walked, one of a type that waits
    /// (`operators.rs`, `compared`).
    Compare {
        node: Node,
        relation: crate::operators::Relation,
        spelling: crate::operators::Spelling<'s>,
        operands: [crate::expression::Operand; 2],
        proposition: bool,
        expected: Expected<Unknown>,
    },
}

/// A step that waits. It is taken up where its placeholder was made.
pub(crate) struct Walk<'s> {
    step: Step<'s>,
    /// The unknown that stands for its term, and the type of that term.
    placeholder: Unknown,
    type_: Value<Unknown>,
    later: Later<Unknown, Option<Place>>,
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
    check: &mut Ck<'s>,
    step: Step<'s>,
    type_: Option<Expected<Unknown>>,
    on: Unknown,
    at: At,
) -> Elab<Typed<Unknown>> {
    let began = check.began();
    let later = check.later();
    let run = check.run_mut();
    let place = run.place(at);
    let asked = match type_ {
        Some(type_) => type_,
        None => {
            let typed = crate::expression::unknown_type(check, at)?;
            check.as_expected(&typed)?
        }
    };
    let type_ = asked.type_();
    let (placeholder, typed) = crate::expression::unknown_at(check, asked, at, Purpose::Part)?;
    // The walk goes on where its placeholder was made, without the name
    // reserved for it.
    // A call or a `match` may give a new value once it is walked: a
    // statement is reserved in front of the one in work, and the part
    // is its name.
    let (typed, reservation) = match &step {
        Step::Call { node, .. } | Step::Match { node, .. } => {
            match crate::front::reserved(check, *node, &began, &typed)? {
                Some((name, reservation)) => (name, Some(reservation)),
                None => (typed, None),
            }
        }
        Step::Check { .. } | Step::Project { .. } | Step::Meet { .. } | Step::Compare { .. } => {
            (typed, None)
        }
    };
    let run = check.run_mut();
    let walk = Walk {
        step,
        placeholder,
        type_,
        later,
        statement: run
            .context
            .last::<crate::context::OpenStatement>()
            .map(|open| open.0),
        reservation,
    };
    let refined = run.refined;
    run.unknowns.wait_walk(
        on,
        Waiting::new(Waits::Walk(Box::new(walk)), place, refined),
    );
    Ok(typed)
}

/// Takes up a walk that was woken: its step goes on where it stood, and
/// its term solves the unknown that stood for it. `forced` says the end
/// of its statement came, and a step that can choose for itself does.
pub(crate) fn take_up(check: &mut Ck<'_>, kept: u32, forced: bool) -> Elab<()> {
    let run = check.run_mut();
    let waiting = run.unknowns.step_mut(kept);
    if !matches!(waiting.what, Waits::Walk(_)) {
        return Ok(());
    }
    let Waits::Walk(walk) = std::mem::replace(&mut waiting.what, Waits::Done) else {
        return Ok(());
    };
    let walk = *walk;
    let at = waiting.place.at;
    let refined = waiting.refined;

    let depth = run.writer.unknown_depth(walk.placeholder);
    let there = crate::elaboration::Surroundings {
        standing: run.unknowns.entry(walk.placeholder).standing,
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
                .map(|(typed, found)| (check.taken_up(typed), found));
            let members = check.undecided_since(around).to_vec();
            (outcome, members)
        });
        crate::elaboration::stand_under(check, under);
        resumed
    });
    let (outcome, members) = outcome;

    let (typed, found) = outcome.map_err(|stop| blame(check, stop, at))?;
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
                .run()
                .context
                .last::<crate::context::OpenStatement>()
                .map(|open| open.0)
                == walk.statement
        {
            check.gives_new_value();
        } else if walk.statement.is_some() {
            return Err(check.run_mut().error(
                Code::CannotInfer,
                at,
                Message::new(
                    "the type of what is called here was not known when its statement ended, and the call takes or gives a value used once: write the type",
                ),
            ));
        }
    }
    // The part is written where the walk stood, under what its branches
    // learned: a function or a tuple is bound with its type, written
    // there (`luminus_kernel`, `fill_unknown`).
    let under = crate::elaboration::stand_under(check, refined);
    let filled = check.fill_unknown(walk.placeholder, typed);
    crate::elaboration::stand_under(check, under);
    filled?;
    match found {
        Some(found) => fits(check, found, walk.type_, at),
        None => crate::unify::drain(check),
    }
}

impl<'s> Step<'s> {
    /// Goes on with the step: its term, and the type it finds where it
    /// was given none.
    fn go_on(
        self,
        check: &mut Ck<'s>,
        forced: bool,
    ) -> Elab<(Typed<Unknown>, Option<Value<Unknown>>)> {
        match self {
            Self::Check { node, expected } => {
                let statement = check.run().statement;
                if let (true, Expression::Tuple { entries }) = (forced, statement.expression(node))
                    && check.waits_on(expected.type_())?.is_some()
                {
                    // A tuple with no type to take makes its own.
                    let typed = tuple_of_its_fields(check, node, entries)?;
                    return Ok((checked(check, node, typed, expected)?, None));
                }
                if let (true, Expression::Number(token)) = (forced, statement.expression(node)) {
                    // A number whose type nothing gave is decided.
                    let typed = crate::literals::number(check, node, token, Some(expected), true)?;
                    return Ok((typed, None));
                }
                Ok((check_against(check, node, expected)?, None))
            }
            Self::Project {
                value,
                subject,
                name,
            } => {
                let typed = project(check, value, subject, name)?;
                let found = typed.type_();
                Ok((typed, Some(found)))
            }
            Self::Call {
                node,
                function,
                subject,
                entries,
            } => {
                let typed = call(check, node, function, subject, entries)?;
                let found = typed.type_();
                Ok((typed, Some(found)))
            }
            Self::Match {
                node,
                scrutinee,
                branches,
                value,
                expected,
            } => {
                let typed = match_on(check, node, scrutinee, branches, value, expected)?;
                Ok((typed, None))
            }
            Self::Meet {
                node,
                given,
                expected,
            } => Ok((crate::meetings::give(check, node, given, expected)?, None)),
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
                Ok((checked(check, node, typed, expected)?, None))
            }
        }
    }

    /// Whether the step is one that chooses for itself where the end of
    /// its statement comes: a tuple, which makes its own type.
    pub(crate) fn chooses(&self, check: &Ck<'s>) -> bool {
        match self {
            Self::Check { node, .. } => matches!(
                check.run().statement.expression(*node),
                Expression::Tuple { .. }
            ),
            _ => false,
        }
    }
}

impl<'s> Step<'s> {
    /// Whether the step is a number that waits on the type expected of
    /// it: it is decided when its definition ends
    /// (`language/values.md`, Literals).
    pub(crate) fn is_number(&self, check: &Ck<'s>) -> bool {
        match self {
            Self::Check { node, .. } => matches!(
                check.run().statement.expression(*node),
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
