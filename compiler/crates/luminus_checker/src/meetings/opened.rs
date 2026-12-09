//! **What opens.** Two types are compared from the top, each before any
//! definition in it is unfolded: a part that converts is kept; where both
//! are one former, constructor or declared member called on arguments,
//! the arguments are compared in turn, a list written as a literal read
//! as its constructor (`heads`, `as_written`); any other part is opened,
//! and so is a part that names a local of the `match` at the first end.
//! A part inside a part opened is opened with it. The
//! former of the token is never opened. This is anti-unification, the
//! least general generalization of two terms (Plotkin, "A note on
//! inductive generalization", 1970; Reynolds, "Transformational systems
//! and the algebraic structure of atomic formulas", 1970), with a part
//! that holds one value at every end, in one token or in several, one
//! erased field (Shared), as Plotkin's same pair of disagreeing terms is
//! one variable.
//!
//! Time: O(the parts of a token's type) at each end; O(the opened parts)
//! to read them where the meeting is decided.

use crate::meetings::meeting::{End, Logged, Opening};
use crate::walk::root::Walking;
use luminus_checker_asking::heads::{argument_types, arguments};
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::{Stopping, node as at_node};
use luminus_rules::HoldsTyping;
use luminus_rules::{Nesting, Value};

/// The part of a value at a path, and the type of its binder there.
pub(crate) fn part_at(
    check: &mut Asking<'_, '_>,
    value: Value,
    path: &[u32],
) -> Stopping<Option<(Value, Value)>> {
    let mut at = value;
    let mut type_ = None;
    for &step in path {
        let Some(values) = arguments(check, at)? else {
            return Ok(None);
        };
        let types = argument_types(check, at, &values)?;
        let (Some(&next), Some(&of)) = (values.get(step as usize), types.get(step as usize)) else {
            return Ok(None);
        };
        (at, type_) = (next, Some(of));
    }
    Ok(type_.map(|type_| (at, type_)))
}

/// The type of a token that crosses with each opened part of it written
/// as `value`: the argument at its path is `value`, and the index at a log
/// is the start joined with `value`.
pub(super) fn written_open(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    meetings: &mut crate::meetings::meeting::Meetings<'_>,
    (meeting, at): (usize, usize),
    type_: Value,
    parts: &[(&Opening, Value)],
) -> Stopping<Value> {
    let mut paths: Vec<(Vec<u32>, Value)> = Vec::with_capacity(parts.len());
    for &(part, value) in parts {
        paths.push(match part {
            Opening::Argument(path) => (path.clone(), value),
            Opening::Entries(log) => {
                let Logged { log, start } =
                    meetings[meeting].crossing.as_ref().unwrap()[at].logs[*log];
                let index = luminus_checker_asking::log_entries::joined(
                    &mut check.asking(),
                    &log,
                    start,
                    value,
                )?;
                (vec![log.position as u32], index)
            }
        });
    }
    let paths: Vec<(&[u32], Value)> = paths
        .iter()
        .map(|(path, value)| (path.as_slice(), *value))
        .collect();
    replaced(&mut check.asking(), type_, &paths)
}

/// A value with the part at each path replaced.
fn replaced(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    value: Value,
    parts: &[(&[u32], Value)],
) -> Stopping<Value> {
    if let Some((_, whole)) = parts.iter().find(|(path, _)| path.is_empty()) {
        return Ok(*whole);
    }
    if parts.is_empty() {
        return Ok(value);
    }
    let value = luminus_checker_asking::heads::as_written(&mut check.asking(), value)?;
    let Some(mut values) = arguments(&mut check.asking(), value)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    for (at, argument) in values.iter_mut().enumerate() {
        let below: Vec<(&[u32], Value)> = parts
            .iter()
            .filter(|(path, _)| path.first() == Some(&(at as u32)))
            .map(|(path, part)| (&path[1..], *part))
            .collect();
        if !below.is_empty() {
            *argument = check.nested(|check| replaced(&mut check.asking(), *argument, &below))?;
        }
    }
    Ok(check
        .typing()
        .with_arguments(value, &values)?
        .ok_or(luminus_rules::Wrong::malformed())?)
}

/// The value of an opened part at an end: the part of its answer's type
/// at the path, or of the type the crossing was fixed at, where the two
/// were one there; or what the end added to the start of a log. LUS2001
/// where its index does not hold the start under what it added: a log
/// only grows.
pub(super) fn opened_at(
    check: &mut Walking<'_>,
    meeting: usize,
    end: usize,
    (crossing, part): (usize, &Opening),
) -> Stopping<Value> {
    let End::Reached(reached) = &check.meetings[meeting].ends[end] else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let held = reached.answers[crossing].type_;
    let path = match part {
        Opening::Argument(path) => path,
        Opening::Entries(log) => {
            if let Some(taken) = &reached.entries[crossing][*log] {
                return Ok(taken.entry);
            }
            let node = reached.node;
            let Logged { log, start } =
                check.meetings[meeting].crossing.as_ref().unwrap()[crossing].logs[*log];
            let index = part_at(&mut check.asking(), held, &[log.position as u32])?
                .map_or(held, |(index, _)| index);
            let at = at_node(node);
            return Err(luminus_checker_asking::log_entries::not_held(
                check.asking().checker,
                at,
                (index, start),
            ));
        }
    };
    if let Some((value, _)) = part_at(&mut check.asking(), held, path)? {
        return Ok(value);
    }
    let fixed = check.meetings[meeting].crossing.as_ref().unwrap()[crossing].type_;
    part_at(&mut check.asking(), fixed, path)?
        .map(|(value, _)| value)
        .ok_or_else(|| luminus_rules::Wrong::malformed().into())
}

/// The type of an opened part: of the argument at its path in the type the
/// crossing was fixed at, or of the index of its log.
pub(super) fn opened_type(
    check: &mut Walking<'_>,
    meeting: usize,
    (crossing, part): (usize, &Opening),
) -> Stopping<Option<Value>> {
    let at = &check.meetings[meeting].crossing.as_ref().unwrap()[crossing];
    match part {
        Opening::Argument(path) => {
            let fixed = at.type_;
            Ok(part_at(&mut check.asking(), fixed, path)?.map(|(_, type_)| type_))
        }
        Opening::Entries(log) => Ok(Some(at.logs[*log].log.of)),
    }
}

/// What opens of a token that crosses, once every end is walked: each
/// argument it opened, but where one is under a log with a start, which
/// opens as the entries each end added to the start, every end reached
/// holding it (`opened_at`).
pub(super) fn openings(
    check: &mut Walking<'_>,
    meeting: usize,
    at: usize,
) -> Stopping<Vec<Opening>> {
    let (opened, logs) = {
        let crossing = &check.meetings[meeting].crossing.as_ref().unwrap()[at];
        (crossing.opened.clone(), crossing.logs.clone())
    };
    let mut openings = Vec::with_capacity(opened.len());
    let mut entries = Vec::new();
    for path in opened {
        match logs
            .iter()
            .position(|logged| path.first() == Some(&(logged.log.position as u32)))
        {
            Some(log) if !entries.contains(&log) => entries.push(log),
            Some(_) => {}
            None => openings.push(Opening::Argument(path)),
        }
    }
    let ends = check.meetings[meeting].ends.len();
    for log in entries {
        let part = Opening::Entries(log);
        for end in 0..ends {
            if check.meetings[meeting].ends[end].answers().is_some() {
                opened_at(check, meeting, end, (at, &part))?;
            }
        }
        openings.push(part);
    }
    Ok(openings)
}
