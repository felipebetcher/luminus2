//! A turn that waits (`language/concurrency.md`, A turn that waits): a
//! call of a loop's name from its own body whose measure need not go
//! down, because it spends an observation, made since the loop's entry,
//! that a signal is unset, one of those the loop names at its entry. The
//! read that decides to turn again may be another one.
//!
//! **What the checker proposes.** A loop names its signals as an erased
//! invariant whose type plays the role `WaitsOn` (`signals_of`). At a
//! call of such a loop where a token of the role `Observed` is in hand
//! whose signal is among them, the call waits: at the binder of the
//! `Obligations` the loop carries it gives the wait the library makes of
//! that `Obligations` and the observation (`threads.lus`, `waited`),
//! found as any call finds what it leaves out, and the measure need not
//! go down there (`measure.rs`). Whether the signal is among those named
//! is decided quietly first, so a call whose observation is of another
//! signal is no wait, and its measure must go down. Where the level of
//! the signal is not below every level the thread owes, the hole of
//! `Below` the wait leaves out says so where the call stands
//! (`language/concurrency.md`, A wait).
//!
//! **What decides.** The rules take a call as a turn that waits where it
//! gives, at a binder, a wait made of that binder itself, over signals
//! that name no binder of the loop (`luminus_rules`, `join.rs`,
//! `termination.rs`). The observation is a token: the call spends it,
//! where the count sees the binder of the `Obligations`, so one
//! observation is one wait. Only an atomic step after its instruction
//! makes one (`luminus_rules`, `replay/region.rs`).
//!
//! **The bound on the turn after a wait.** The rule bounds the measure
//! of the turn after a wait by the measure of the call that entered the
//! loop, in the one order of their cycle. Here a loop's measure is an
//! order of its own, under the measure of each definition and loop
//! around it: a call of one of those from inside the loop goes down from
//! that one's own head, whatever the loop's measure is (`measure.rs`,
//! `luminus_rules`, `termination.rs`). So the order of the cycle is the
//! lexicographic one, the measure around first, and every turn of the
//! loop is below the call that entered it there: the turn after a wait
//! may take any measure of the loop's own.
//!
//! Time: at a call of a loop that names signals, O(its binders), the
//! tokens of the role `Observed` in hand, and one decision of membership
//! for each until one holds.

use crate::walk::root::Walking;
use luminus_abstract_syntax::Node;
use luminus_checker_asking::operands::Operand;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_goals::answer::Quietly;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_state::checker::{Stopping, Tried, attempt, node as at_node};
use luminus_checker_state::waited::Waited;
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::TypingReads;
use luminus_rules::Value;

/// The signals a loop names, of the type of its invariant that plays
/// `WaitsOn`, and the place of that binder in the scope: the first such
/// binder of the scope from `depth`, where the binders of its join point
/// begin. None where it names none.
pub(crate) fn signals_of(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    depth: usize,
) -> Stopping<Option<(Value, usize)>> {
    if check.checker.members.offered(Role::WaitsOn).is_none() {
        return Ok(None);
    }
    let from = depth.min(check.checker.scope.entries().len());
    let locals: Vec<luminus_rules::Local> = check.checker.scope.entries()[from..]
        .iter()
        .map(|entry| entry.local)
        .collect();
    for (at, local) in locals.into_iter().enumerate() {
        let type_ = check.checker.rules.local_type(local);
        if let Some(signals) = argument_of_role(&mut check.asking(), type_, Role::WaitsOn)? {
            return Ok(Some((signals, from + at)));
        }
    }
    Ok(None)
}

/// The first argument of a type whose head is the former that plays
/// `role`. O(the head of the type).
pub(super) fn argument_of_role(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    type_: Value,
    role: Role,
) -> Stopping<Option<Value>> {
    let type_ = check.checker.rules.converting().weak_head(type_)?;
    let plays = match luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        type_,
    )? {
        Some((mentioned, Some(_))) => luminus_checker_state::roles::plays(
            check.checker,
            mentioned.block,
            mentioned.member,
            role,
        ),
        _ => false,
    };
    if !plays {
        return Ok(None);
    }
    luminus_checker_tokens::call::fuel::type_argument(&mut check.asking(), type_, 0)
}

/// The wait a call of a loop that names `signals`, by its binder at
/// `named_at` in the scope, gives at the `Obligations` it carries,
/// `obligations` the operand it would give there: the call of `waited` at
/// the signals and the signal of the first observation in hand that is
/// among them, its other binders found where the call stands. An
/// observation the loop was given, by what it carries, was made before
/// its entry, and is none (`language/concurrency.md`, A turn that waits):
/// only one made since its binders came in counts.
/// `Err` gives the operand back where no observation counts.
pub(crate) fn wait(
    check: &mut Walking<'_>,
    node: Node,
    (signals, named_at): (Value, usize),
    obligations: Operand,
) -> Stopping<Result<Operand, Operand>> {
    let Some(key) = check
        .checker
        .members
        .offered(Role::Observed)
        .map(luminus_checker_state::roles::Played::key)
    else {
        return Ok(Err(obligations));
    };
    let head = luminus_checker_asking::token_requests::Head::Former(key);
    let tokens = luminus_checker_asking::unify::tokens_here(&mut check.asking(), &head)?;
    for token in tokens {
        if (token.position() as usize) <= named_at {
            continue;
        }
        let Some(signal) =
            luminus_checker_tokens::call::fuel::type_argument(&mut check.asking(), token.type_, 0)?
        else {
            continue;
        };
        if !named_where_paths_meet(check, node, signals, signal)? {
            continue;
        }
        let part = luminus_rules::Typing::part_apart(check, |check| {
            let subject = check.checker.rules.counting().subject();
            let function = luminus_checker_asking::library::library(
                check.asking().checker,
                node,
                Role::Waited,
                "a turn that waits",
            )?;
            let operands = vec![
                Operand::Value {
                    node,
                    value: signals,
                },
                Operand::Value {
                    node,
                    value: signal,
                },
                Operand::LeftOut(node),
                Operand::LeftOut(node),
                Operand::LeftOut(node),
                Operand::LeftOut(node),
                obligations,
            ];
            crate::calls::written::call_with(check, node, function, subject, operands, None)
        })?;
        return Ok(Ok(Operand::Walked { node, part }));
    }
    Ok(Err(obligations))
}

/// What the decision whether a signal is among those named answers.
enum Named {
    Yes,
    No,
    /// The search spent this budget: a limit, which only refuses.
    Stopped(luminus_rules::Budget),
}

/// Holds no value of the region: it may leave an attempt given up.
// tidy(decides leaves_for): `Named`, whether a signal is among those named: no value
impl luminus_checker_state::checker::Leaves for Named {}

/// `named`, read where the paths to the call of the loop meet: a probe
/// that waits presses what it waits on, and is LUS2002 where that fixes
/// nothing (`language/syntax.md`, Where paths meet).
// tidy(forces_wait paths_meet): a call of a loop, whose probe of a signal reads what the paths to
// it leave
fn named_where_paths_meet(
    check: &mut Walking<'_>,
    node: Node,
    signals: Value,
    signal: Value,
) -> Stopping<bool> {
    let at = luminus_checker_tokens::waits::stages::Boundary::paths_meet();
    luminus_checker_tokens::waits::stages::pressed(check, at, |check| {
        named(check, node, signals, signal)
    })
}

/// Whether `signal` is among `signals`: the goal of the binder `named` of
/// `waited` at the two, decided quietly, and nothing of it kept. A search
/// that spends its budget says so, as a limit does. A probe that waits on
/// an unknown made before the attempt passes the wait up; one made since
/// is the probe's own, and answers no.
// tidy(decides quietly): that the signal of an observation is one a loop names, where the call
// stands
fn named(check: &mut Walking<'_>, node: Node, signals: Value, signal: Value) -> Stopping<bool> {
    let made = luminus_checker_state::checker::unknowns(&mut check.checker).made();
    let tried = attempt(check, |check| {
        let function = luminus_checker_asking::library::library(
            check.asking().checker,
            node,
            Role::Waited,
            "a turn that waits",
        )?;
        let mut binders = check
            .checker
            .rules
            .converting()
            .telescope(function.type_())?;
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut binders, signals)?;
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut binders, signal)?;
        // The observation, which the goal does not read.
        check.checker.rules.converting().bind(&mut binders)?;
        let goal = check.checker.rules.converting().parameter(&binders)?;
        let read = match luminus_checker_search::driver::hole_quietly(
            &mut check.searching(),
            goal,
            at_node(node),
            None,
        )
        .none_where_made_since(made)?
        {
            Some((Quietly::Proved(()), _, _)) => Named::Yes,
            Some((Quietly::Stopped(budget), _, _)) => Named::Stopped(budget),
            Some((Quietly::Refuted(_) | Quietly::NoAnswer, _, _)) | None => Named::No,
        };
        Ok(Tried::<(), Named>::GivenUp(read))
    })?;
    match tried {
        Tried::GivenUp(Named::Yes) => Ok(true),
        Tried::GivenUp(Named::No) | Tried::Kept(()) => Ok(false),
        Tried::GivenUp(Named::Stopped(budget)) => Err(check.checker.error_found_by(
            luminus_diagnostics::Code::BudgetPassed,
            "errors.md#limits",
            at_node(node),
            luminus_checker_state::checker::passed(
                "the decision whether the signal of an observation is one the loop names",
                budget,
            ),
        )),
    }
}
