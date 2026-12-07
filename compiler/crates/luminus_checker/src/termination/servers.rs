//! A server loop (`language/values.md`, How it ends, 4): a loop with no
//! measure where each turn's `did` holds an event the library declares
//! observable, and the thread owes nothing at each call of its name. A
//! turn may instead make a limit go down, which a turn with an event may
//! set again.
//!
//! **What the checker proposes.** At a call of a loop on a path of its
//! head, for each `Effects` it carries, the head found what the turn did
//! (`luminus_checker_unification`, `heads.rs`, `grown`, `Turned`): `done`, the
//! trace at the head of the turn, taken off the trace of the token on the
//! path, gives `did`, and the first of the casts the head writes on the
//! token, each along a law of the monoid, make its trace `now`, `did` in
//! front of `done`. This reads the one taking off the head read, so a
//! turn after calls whose traces are not known, where the taking off
//! regroups by associativity, is read with the casts the head writes.
//! Whether `now` is `did` in front of `done`, and whether the turn made
//! progress, `Progress(did)` of `effects.lus`, are decided quietly first,
//! so a call that did no event `Observable` holds of is no turn of a
//! server loop, and its measure must go down. Where both hold, the call
//! gives at that binder what `progressed` gives of the token cast to
//! `now`, cast on as the head casts it to the binder's, and its measure
//! need not go down (`measure.rs`).
//! That is so only where the join point carries the `Obligations` of its
//! thread with nothing owed (`luminus_rules`, `join.rs`,
//! `carries_obligations`): a turn that made progress anywhere else is no
//! turn of a server loop, and where no measure goes down the error says
//! why. A turn that also waits is taken as one that waits (`waits.rs`).
//!
//! **What decides.** The rules take a call as a turn of a server loop
//! where it gives, at a binder of an `Effects`, `progressed` applied to
//! the trace that binder has at the head of the turn, and the join point
//! carries `Obligations(_, .Nil)` (`luminus_rules`, `join.rs`,
//! `arguments.rs`, `Passed::Progressed`). The type of `progressed`, which
//! the checker checks where the role is declared, says the rest: the token
//! it takes has `did` in front of `done`, and the turn made progress.
//!
//! **Why it ends.** The measure is the pair of the events left before an
//! arbitrary N-th one, and the turns left before the next event: a turn
//! with an event makes the first go down and may set the second to any
//! value, and any other turn keeps the first and makes the second go down
//! (`measure.rs`, which searches the second). The order is lexicographic
//! on two naturals, so for every N the run reaches its N-th observable
//! event or leaves the loop: the loop does no infinite run of turns with
//! no event, which is liveness in the sense of Alpern and Schneider
//! ("Defining liveness", IPL 1985; read: a property no finite prefix
//! rules out, each prefix extended to one more event), not termination.
//! It is the finite stuttering of Trillium's Fairis (Timany et al.,
//! "Trillium", POPL 2024, section 4.3, `Fuel(M)`; read): a step that is no
//! step of the model makes a fuel go down, and a step of the model may
//! set it again, below a cap that a refinement fixes only so that the
//! model branches finitely, which a liveness argument does not ask; so
//! the limit here is set again to any value. A thread that may run
//! forever owes nothing, as one that enters `unbounded` code: a thread
//! that waits on a signal waits on a thread that owes it (the
//! obligations of Leino, Müller and Smans, "Deadlock-free channels and
//! locks", ESOP 2010; recalled, not read). The events count only as the
//! library makes them: only a function that runs makes one `Observable`
//! holds of (`effects.lus`), and the model keeps no trace (`model/`,
//! `effects.lus`).
//!
//! Time: at a call of a loop on a path of its head that carries an
//! `Obligations` at `.Nil`, O(what it carries), and two quiet decisions
//! for each `Effects` until one holds; the taking off is the head's.

use crate::walk::root::Walking;
use luminus_abstract_syntax::Node;
use luminus_checker_goals::answer::Quietly;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_goals::view::Searching;
use luminus_checker_state::checker::{Stopping, Tried, attempt, node as at_node};
use luminus_checker_unification::heads::Answered;
use luminus_checker_unification::operands::Operand;
use luminus_checker_unification::view::Asking;
use luminus_checker_unification::view::HoldsAsking;
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::TypingReads;
use luminus_rules::{Typed, Value};

/// What a call of a loop is to a server loop.
pub(crate) enum Turn {
    /// A turn of a server loop.
    Progressed(Progressed),
    /// A turn that made progress, where the loop does not carry the
    /// `Obligations` of its thread with nothing owed: no turn of a server
    /// loop, and the error says so where its measure does not go down.
    Owes,
}

/// A turn of a server loop, found at a call: the place of the `Effects`
/// among what the loop carries, and the three traces `progressed` is
/// given.
pub(crate) struct Progressed {
    pub(crate) carried: usize,
    /// How many of the head's casts on the token make its index `now`.
    pub(crate) casts: usize,
    done: Value,
    did: Value,
    now: Value,
}

/// The turn of a server loop a call of a loop is, where it made
/// progress: the first `Effects` the loop carries whose turn did an
/// observable event. `join` is the join point and `answered` the tokens
/// the head found on the call's path, with what each turn did
/// (`Turned`).
pub(crate) fn progressed_at(
    check: &mut luminus_checker_goals::view::Searching<'_, '_>,
    node: Node,
    join: luminus_rules::Local,
    answered: &[Answered],
) -> Stopping<Option<Turn>> {
    if check.checker.members.offered(Role::Progressed).is_none() {
        return Ok(None);
    }
    // The thread owes nothing at each call of its name.
    let type_ = check.checker.rules.local_type(join);
    let owes_nothing = check.typing().carries_obligations(type_)?;
    for answer in answered {
        let Some(turned) = answer.turned else {
            continue;
        };
        if crate::termination::waits::argument_of_role(
            &mut check.asking(),
            answer.held.type_,
            Role::Effects,
        )?
        .is_none()
        {
            continue;
        }
        let logs = luminus_checker_unification::log_entries::logs_of(
            &mut check.asking(),
            answer.held.type_,
        )?;
        let Some(log) = logs.iter().find(|log| log.position == 0) else {
            continue;
        };
        // The token's index once cast along the casts to the turn.
        let now = luminus_checker_unification::log_entries::joined(
            &mut check.asking(),
            log,
            turned.done,
            turned.did,
        )?;
        let turn = Progressed {
            carried: answer.carried,
            casts: turned.casts,
            done: turned.done,
            did: turned.did,
            now,
        };
        if made_progress(&mut check.searching(), node, &turn)? {
            return Ok(Some(match owes_nothing {
                true => Turn::Progressed(turn),
                false => Turn::Owes,
            }));
        }
    }
    Ok(None)
}

/// What `progressed` gives of `token`, the `Effects` of a turn that made
/// progress.
pub(crate) fn given(
    check: &mut Walking<'_>,
    node: Node,
    turn: &Progressed,
    token: Typed,
) -> Stopping<Typed> {
    let subject = check.checker.rules.counting().subject();
    let function = luminus_checker_unification::library::library(
        check.asking().checker,
        node,
        Role::Progressed,
        "a turn of a server loop",
    )?;
    let operands = vec![
        Operand::Value {
            node,
            value: turn.done,
        },
        Operand::Value {
            node,
            value: turn.did,
        },
        Operand::Value {
            node,
            value: turn.now,
        },
        Operand::LeftOut(node),
        Operand::Walked { node, part: token },
        Operand::LeftOut(node),
    ];
    crate::calls::written::call_with(check, node, function, subject, operands, None)
}

/// What the decision of a goal of `progressed` answers.
enum Decided {
    Yes,
    No,
    /// The search spent this budget: a limit, which only refuses.
    Stopped(luminus_rules::Budget),
}

/// Holds no value of the region: it may leave an attempt given up.
// tidy(decides leaves_for): `Decided`, whether a goal of a turn's progress holds: no value
impl luminus_checker_state::checker::Leaves for Decided {}

/// Whether a turn made progress: the goals of `grown` and `progress` of
/// `progressed` at its traces, decided quietly, and nothing of them
/// kept. A search that spends its budget says so, as a limit does.
fn made_progress(
    check: &mut luminus_checker_goals::view::Searching<'_, '_>,
    node: Node,
    turn: &Progressed,
) -> Stopping<bool> {
    let tried = attempt(check, |check| {
        let function = luminus_checker_unification::library::library(
            check.asking().checker,
            node,
            Role::Progressed,
            "a turn of a server loop",
        )?;
        let mut binders = check
            .checker
            .rules
            .converting()
            .telescope(function.type_())?;
        for value in [turn.done, turn.did, turn.now] {
            luminus_checker_unification::unify::give_fitted(
                &mut check.asking(),
                &mut binders,
                value,
            )?;
        }
        // That `now` is `did` in front of `done`: by conversion, as the
        // taking off found it where it used no law of the monoid.
        let grown = check.checker.rules.converting().parameter(&binders)?;
        if !sides_convert(&mut check.asking(), grown)? {
            return Ok(Tried::<(), Decided>::GivenUp(Decided::No));
        }
        // The proof of `grown` and the token, which the goal of
        // `progress` does not read.
        check.checker.rules.converting().bind(&mut binders)?;
        check.checker.rules.converting().bind(&mut binders)?;
        let progress = check.checker.rules.converting().parameter(&binders)?;
        Ok(Tried::GivenUp(decided(
            &mut check.searching(),
            node,
            progress,
        )?))
    })?;
    match tried {
        Tried::GivenUp(Decided::Yes) => Ok(true),
        Tried::GivenUp(Decided::No) | Tried::Kept(()) => Ok(false),
        Tried::GivenUp(Decided::Stopped(budget)) => Err(check.checker.error_found_by(
            luminus_diagnostics::Code::BudgetPassed,
            "errors.md#limits",
            at_node(node),
            luminus_checker_state::checker::passed(
                "the decision whether a turn of a loop made progress",
                budget,
            ),
        )),
    }
}

/// Whether the two sides of an `Equal` convert as they stand.
// tidy(decides converts_with_parts_open): that a turn's trace is what it did in front of the trace
// at the head, once cast along the laws the head's taking off used
fn sides_convert(check: &mut Asking<'_, '_>, goal: Value) -> Stopping<bool> {
    let Some((luminus_rules::terms::Known::Equal { .. }, sides)) =
        check.checker.rules.converting().known_applied(goal)?
    else {
        return Ok(false);
    };
    let [_, left, right] = sides[..] else {
        return Ok(false);
    };
    check.converts_with_parts_open(left, right)
}

/// A goal decided quietly where the call stands, nothing of it kept.
// tidy(decides quietly): that a turn of a loop made progress, where the call stands
// tidy(waits stop_waits): a quiet probe whether a turn made progress, taken back whole: one that
// waits shows no progress, and the call's measure must go down
fn decided(check: &mut Searching<'_, '_>, node: Node, goal: Value) -> Stopping<Decided> {
    Ok(
        match luminus_checker_search::driver::quietly(
            check,
            goal,
            Some(at_node(node)),
            None,
            |_, _| (),
        ) {
            Ok(Quietly::Proved(_)) => Decided::Yes,
            Ok(Quietly::Stopped(budget)) => Decided::Stopped(budget),
            // A probe that waits says nothing of the turn: the call is no
            // turn of a server loop, and its measure must go down.
            Ok(Quietly::Refuted(()) | Quietly::NoAnswer)
            | Err(luminus_checker_state::checker::Stop::Waits(_)) => Decided::No,
            Err(stop) => return Err(stop),
        },
    )
}
