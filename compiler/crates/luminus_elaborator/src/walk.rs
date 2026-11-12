//! A part of the source whose walk waits on an unknown.
//!
//! Some steps of the walk read the head of a type: a lambda, a
//! constructor and a tuple read the type expected of them, and a field, a
//! call and a `match` read the type of the value they take. Where that
//! head is an unknown the step cannot go on, and nothing is wrong: a later
//! argument, or the type expected of the call, may solve it. The step is
//! then kept as a `Walk`, and an unknown stands for its term, so that
//! everything after it goes on.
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
//! A walk is taken up only between comparisons, never inside one that may
//! be given up, so nothing undoes a walk.
//!
//! Time: O(1) to keep a walk, O(1) to wake it, and to take it up the
//! binders between the scope it stood in and the scope it is taken up
//! from (`Elaboration::move_to`), nothing where it stood in a scope still
//! open around that one. Space: one entry for each walk kept.

use luminus_diagnostics::{Code, Message};
use luminus_kernel::Writing as _;
use luminus_kernel::{Environment, Later, Subject, Typed, Value};
use luminus_syntax::{Children, Expression, Node, Token};
use luminus_terms::{Member, Term, Unknown};

use crate::elaboration::{Ck, Elab, Role, Waiting, Waits, blame, node as at_node};
use crate::expression::{call, check_against, match_on, project, tuple_of_its_fields};
use crate::names::{At, Place};
use crate::unify::fits;

/// A step of the walk that reads the head of a type, with what it was
/// given.
pub(crate) enum Step<'s> {
    /// An expression against the type expected of it.
    Check {
        node: Node,
        expected: Value<Unknown>,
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
        value: (Term, Value<Unknown>, Value<Unknown>),
        subject: Subject,
        expected: Value<Unknown>,
    },
}

/// A step that waits, and where it stood.
pub(crate) struct Walk<'s> {
    step: Step<'s>,
    /// The unknown that stands for its term, and the type of that term.
    placeholder: Unknown,
    type_: Value<Unknown>,
    /// The innermost binder of the scope it stood in.
    scope: Option<u32>,
    /// The names bound to modules where it stood.
    aliases: u32,
    environment: Environment,
    self_value: Option<Member>,
    self_type: Option<Member>,
    later: Later<Unknown, Option<Place>>,
    /// The statement whose value it stood in; none at the top of a
    /// definition.
    statement: Option<u32>,
}

/// Keeps a step until `on` is solved. The answer is the term that stands
/// for the step and its type: `type_`, or an unknown where the step finds
/// its type. O(1).
pub(crate) fn postpone<'s>(
    check: &mut Ck<'s>,
    step: Step<'s>,
    type_: Option<Value<Unknown>>,
    on: Unknown,
    at: At,
) -> Elab<Typed<Unknown>> {
    let later = check.later();
    let run = check.run_mut();
    let place = run.place(at);
    let environment = run.writer.environment_now();
    let type_ = match type_ {
        Some(type_) => type_,
        None => {
            let typed = crate::expression::unknown_type(check, at)?;
            check.value(&typed)?
        }
    };
    let asked = check.expecting(type_);
    let (placeholder, typed) = crate::expression::unknown_at(check, asked, at, Role::Part)?;
    let run = check.run_mut();
    let walk = Walk {
        step,
        placeholder,
        type_,
        scope: run.here(),
        aliases: run.aliases,
        environment,
        self_value: run.self_value,
        self_type: run.self_type,
        later,
        statement: run.statements_open.last().copied(),
    };
    let refined = run.refined;
    run.waiting.push(Waiting {
        what: Waits::Walk(walk),
        place,
        refined,
        next: None,
    });
    let kept = run.waiting.len() as u32 - 1;
    run.unsettled_walks.push(kept);
    run.wait(on, kept);
    Ok(typed)
}

/// Takes up a walk that was woken: its step goes on where it stood, and
/// its term solves the unknown that stood for it. `forced` says the end
/// of its statement came, and a step that can choose for itself does.
pub(crate) fn take_up(check: &mut Ck<'_>, kept: u32, forced: bool) -> Elab<()> {
    let run = check.run_mut();
    let waiting = &mut run.waiting[kept as usize];
    if !matches!(waiting.what, Waits::Walk(_)) {
        return Ok(());
    }
    let Waits::Walk(walk) = std::mem::replace(&mut waiting.what, Waits::Done) else {
        return Ok(());
    };
    let at = waiting.place.at;
    let refined = waiting.refined;

    // Where the walk is taken up from, to come back to.
    let from = (
        run.here(),
        run.writer.environment_now(),
        run.self_value,
        run.self_type,
    );
    let aliases = std::mem::replace(&mut run.aliases, walk.aliases);
    let result_parameters = run.result_parameters.take();
    let depth = run.writer.unknown_depth(walk.placeholder);
    run.move_to(walk.scope);
    let detached = run.writer.detach(depth);
    run.writer
        .stand_in(luminus_kernel::Fresh::NEW, walk.environment);
    run.self_value = walk.self_value;
    run.self_type = walk.self_type;

    // Terms were written around where the walk stood: nothing is bound
    // in front from it. What the branches around it learned is in force
    // again.
    let under = crate::elaboration::stand_under(check, refined);
    let (outcome, raised) = check.resume(&walk.later, |check| {
        crate::front::closed(check, |check| walk.step.go_on(check, forced))
    });
    crate::elaboration::stand_under(check, under);

    let run = check.run_mut();
    run.writer.abandon(depth);
    run.writer.attach(detached);
    run.move_to(from.0);
    run.aliases = aliases;
    run.writer.stand_in(luminus_kernel::Fresh::NEW, from.1);
    (run.self_value, run.self_type) = (from.2, from.3);
    run.result_parameters = result_parameters;

    let (typed, found) = outcome.map_err(|stop| blame(check, stop, at))?;
    if raised != luminus_kernel::Verdict::Term {
        // The call gives a new value: the statement that binds it must
        // know before its name is bound.
        if walk.statement.is_some() && check.run().statements_open.last() == walk.statement.as_ref()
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
    check.fill_unknown(walk.placeholder, typed)?;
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
                    && check.waits_on(expected)?.is_some()
                {
                    // A tuple with no type to take makes its own.
                    let (term, found) = tuple_of_its_fields(check, node, entries)?;
                    fits(check, found, expected, at_node(node))?;
                    return Ok((crate::expression::door(check, (term, expected)), None));
                }
                if let (true, Expression::Number(token)) = (forced, statement.expression(node)) {
                    // A number whose type nothing gave is decided.
                    let (term, _) =
                        crate::literals::number(check, node, token, Some(expected), true)?;
                    return Ok((crate::expression::door(check, (term, expected)), None));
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
                subject,
                expected,
            } => {
                let term = match_on(check, node, scrutinee, branches, value, subject, expected)?;
                Ok((crate::expression::door(check, (term, expected)), None))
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
            _ => false,
        }
    }
}

impl<'s> Walk<'s> {
    pub(crate) fn step(&self) -> &Step<'s> {
        &self.step
    }
}
