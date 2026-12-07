//! A call of a loop and of its join point: its written variables and what
//! it carries at their current values, on a path of its head where the
//! head decides parts (`call_on_path`, `turned`), and whether it waits
//! (`waited_at`, `waits.rs`).
//!
//! Time: O(the loop's binders) at each call.

use crate::calls::written::call_with;
use crate::loops::entry::handed_operands;
use crate::loops::in_work::InWork;
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Children, Node};
use luminus_checker_asking::heads::{Handed, standing};
use luminus_checker_asking::operands::Operand;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_state::checker::CheckAsked;
use luminus_checker_state::checker::{Stopping, node as at_node};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Message};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::TypingReads;
use luminus_rules::{Expected, Fresh, Typed, Value};

/// A call of a loop: its written variables and what it carries at their
/// current values, and its invariants as `entries` writes them, by name,
/// and found where they are left out.
pub(super) fn call_loop<'s>(
    check: &mut Walking<'s>,
    node: Node,
    of: usize,
    entries: Option<Children<'s>>,
) -> Stopping<Typed> {
    let (join, written, carried) = {
        let in_work = &check.frames.get::<InWork>(of);
        (
            in_work.join,
            in_work.written.clone(),
            in_work.carried.clone(),
        )
    };
    call_join(
        check,
        node,
        (join, &written, &carried),
        (None, Vec::new()),
        entries,
    )
}

/// A call of a loop's join point: its written variables and what it
/// carries at their current values, the opened parts where it has them,
/// and its invariants as `entries` writes them, by name, and found where
/// they are left out.
pub(super) fn call_join<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (join, written, carried): (luminus_rules::Local, &[&'s str], &[Handed<'s>]),
    (opened, answered): (
        Option<Operand>,
        Vec<luminus_checker_asking::heads::Answered>,
    ),
    entries: Option<Children<'s>>,
) -> Stopping<Typed> {
    // The loop asks that what each call hands its head be of the type
    // there (`language/values.md`, `loop`): a mismatch said at the call
    // names it, and so does the proof of a cast written for it.
    let place = check.checker.here.place(at_node(node));
    let asked = CheckAsked(Some((place, "values.md#loop")));
    luminus_structures::setting::with(check, asked, |check| {
        join_called(
            check,
            node,
            (join, written, carried),
            (opened, answered),
            entries,
        )
    })
}

/// `call_join`, under the setting that names the loop.
fn join_called<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (join, written, carried): (luminus_rules::Local, &[&'s str], &[Handed<'s>]),
    (opened, answered): (
        Option<Operand>,
        Vec<luminus_checker_asking::heads::Answered>,
    ),
    entries: Option<Children<'s>>,
) -> Stopping<Typed> {
    let statement = check.checker.here.statement();
    let given = written.len() + usize::from(opened.is_some());
    // A turn of a server loop gives the `Effects` it carries through
    // `progressed` (`servers.rs`).
    let server = match loop_depth(check, join) {
        Some(_) => turn_at_call(check, node, join, &answered)?,
        None => None,
    };
    let progressed = match &server {
        Some(crate::termination::servers::Turn::Progressed(turn)) => Some(turn),
        Some(crate::termination::servers::Turn::Owes) | None => None,
    };
    let mut operands = handed_operands(check, node, written, carried, &answered, progressed)?;
    if let Some(opened) = opened {
        operands.insert(written.len(), opened);
    }
    let waits = match progressed {
        Some(_) => false,
        None => waited_at(check, node, join, carried, &mut operands[given..])?,
    };
    for entry in entries.into_iter().flatten() {
        let entry = statement.entry(entry);
        if entry.name.is_none() {
            return Err(check.checker.error(
                Code::WrongNumberOfArguments,
                at_node(entry.value),
                Message::new(
                    "a call of a loop gives an invariant by its name: the written variables go by themselves",
                ),
            ));
        }
    }
    let subject = check.checker.rules.counting().subject();
    let function = check.typing().variable(Fresh::NEW, join)?;
    let written = entries.map(|entries| (entries, crate::calls::entries::Callee::Counted));
    let called = call_with(check, node, function, subject, operands, written)?;
    let turn = match (waits, &server) {
        (true, _) => Some(luminus_checker_tokens::call::fuel::Turn::Waited),
        (false, Some(crate::termination::servers::Turn::Progressed(_))) => {
            Some(luminus_checker_tokens::call::fuel::Turn::Progressed)
        }
        (false, Some(crate::termination::servers::Turn::Owes)) => {
            Some(luminus_checker_tokens::call::fuel::Turn::Owes)
        }
        (false, None) => None,
    };
    if let Some(turn) = turn {
        crate::termination::measure::turn_at_last_call(&mut check.tokens, join, turn);
    }
    Ok(called)
}

/// The place in the scope where the binders of a loop in work begin, by
/// its join point. O(the loops in work).
/// The argument at `argument` of the type of the binder of the value
/// carried at `carried` of a head, where the walk stands in its body: at
/// a log, the index at the head of the turn. None outside the body.
pub(super) fn at_the_turn(
    check: &mut Walking<'_>,
    head: usize,
    carried: usize,
    argument: u32,
) -> Stopping<Option<Value>> {
    let (join, written) = {
        let at = &check.asking.heads()[head];
        (at.join, at.written.len())
    };
    let Some(depth) = loop_depth(check, join) else {
        return Ok(None);
    };
    // The written variables, then the opened parts, then what is carried.
    let Some(entry) = check
        .checker
        .scope
        .entries()
        .get(depth + written + 1 + carried)
    else {
        return Ok(None);
    };
    let type_ = check.checker.rules.local_type(entry.local);
    Ok(
        crate::meetings::opened::part_at(&mut check.asking(), type_, &[argument])?
            .map(|(value, _)| value),
    )
}

fn loop_depth(check: &Walking<'_>, join: luminus_rules::Local) -> Option<usize> {
    check
        .frames
        .iter::<InWork>()
        .find(|(_, in_work)| in_work.join == join)
        .map(|(_, in_work)| in_work.depth)
}

/// Whether a call of a loop waits (`waits.rs`): the loop names the
/// signals it waits on, it carries an `Obligations`, and an observation
/// of one of them is in hand. Where it does, the operand of the
/// `Obligations` among `carried`, the operands of what it carries, is the
/// wait. O(what it carries), beside `waits::wait`.
fn waited_at<'s>(
    check: &mut Walking<'s>,
    node: Node,
    join: luminus_rules::Local,
    carried: &[Handed<'s>],
    operands: &mut [Operand],
) -> Stopping<bool> {
    let Some(depth) = loop_depth(check, join) else {
        return Ok(false);
    };
    let Some(signals) = crate::termination::waits::signals_of(&mut check.asking(), depth)? else {
        return Ok(false);
    };
    for (at, &handed) in carried.iter().enumerate() {
        if !handed.token || handed.cell {
            continue;
        }
        let local = standing(&check.checker, handed)?;
        let type_ = check.checker.rules.local_type(local);
        let type_ = check.checker.rules.converting().weak_head(type_)?;
        let is_obligations = match luminus_checker_asking::shapes::called(
            &mut check.asking(),
            luminus_checker_asking::shapes::Stands::AsItStands,
            type_,
        )? {
            Some((mentioned, Some(_))) => luminus_checker_state::roles::plays(
                &mut check.checker,
                mentioned.block,
                mentioned.member,
                luminus_names::role_table::Role::Obligations,
            ),
            _ => false,
        };
        if !is_obligations {
            continue;
        }
        let Some(slot) = operands.get_mut(at) else {
            return Ok(false);
        };
        let given = std::mem::replace(slot, Operand::LeftOut(node));
        return match crate::termination::waits::wait(check, node, signals, given)? {
            Ok(wait) => {
                *slot = wait;
                Ok(true)
            }
            Err(given) => {
                *slot = given;
                Ok(false)
            }
        };
    }
    Ok(false)
}

/// The operand of the opened parts of a loop's head on a path: the tuple
/// of their values there, at the entry where `path` is none; left out
/// where a value is missing, so that the call says what is wrong.
pub(super) fn opened_operand(
    asking: &luminus_checker_asking::view::AskingKept<'_>,
    node: Node,
    head: usize,
    path: Option<usize>,
) -> Operand {
    let values: Option<Vec<Value>> =
        luminus_checker_asking::heads::opened_values(asking, head, path)
            .into_iter()
            .collect();
    match values {
        Some(values) => Operand::Values { node, values },
        None => Operand::LeftOut(node),
    }
}

/// A call of a loop taken up once its head is decided (`steps.rs`,
/// `Step::Turn`): the call of its join point with the opened parts of
/// its path.
pub(crate) fn turned<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (head, path, entries): (usize, usize, Option<Children<'s>>),
    expected: Expected,
) -> Stopping<Typed> {
    let typed = call_on_path(check, node, (head, path, entries))?;
    luminus_checker_tokens::call::checked::checked(&mut check.tokens(), node, typed, expected)
}

/// The call of a loop's join point on a path of its decided head: the
/// opened parts and the tokens that answered there.
pub(super) fn call_on_path<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (head, path, entries): (usize, usize, Option<Children<'s>>),
) -> Stopping<Typed> {
    let (join, written, carried) = {
        let at = &check.asking.heads()[head];
        (at.join, at.written.clone(), at.carried.clone())
    };
    let opened = opened_operand(&check.asking, node, head, Some(path));
    let answered = luminus_checker_asking::heads::answers(&check.asking, head, path);
    call_join(
        check,
        node,
        (join, &written, &carried),
        (Some(opened), answered),
        entries,
    )
}

/// Whether a call of a loop from inside it is a turn of a server loop
/// (`servers.rs`, `progressed_at`), read where its paths meet: a probe
/// that waits presses what it waits on, and is LUS2002 where that fixes
/// nothing (`language/syntax.md`, Where paths meet).
// tidy(forces_wait paths_meet): a call of a loop, whose probe of a turn reads what the paths to it
// leave
fn turn_at_call(
    check: &mut Walking<'_>,
    node: Node,
    join: luminus_rules::Local,
    answered: &[luminus_checker_asking::heads::Answered],
) -> Stopping<Option<crate::termination::servers::Turn>> {
    let at = luminus_checker_tokens::waits::stages::Boundary::paths_meet();
    luminus_checker_tokens::waits::stages::pressed(check, at, |check| {
        crate::termination::servers::progressed_at(&mut check.searching(), node, join, answered)
    })
}
