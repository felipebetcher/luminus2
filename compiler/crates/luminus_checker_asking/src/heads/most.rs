//! The token that keeps the most of a type where the walk stands
//! (`most`): the live tokens of its former, compared from the top, each
//! argument kept where it converts and opened otherwise (`differing`),
//! and the one whose parts that differ are among those of every other
//! (`covering`). A loop's head reads it at a call (`heads.rs`,
//! `answering`), and a meeting where tokens cross.
//!
//! Time: O(the live tokens of the former times the size of their types),
//! each argument a conversion.

use crate::token_requests::Held;
use crate::view::Asking;
use luminus_checker_state::checker::Stopping;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::Nesting;
use luminus_rules::Value;

/// Which token keeps the most of a type.
pub enum Most {
    One(Held),
    None,
    Several,
}

/// The token of the former of `type_` that keeps the most of it where the
/// walk stands, none where none does or two keep as much: a loop's head
/// reads it at a call, and the call says what is wrong when it is made.
pub(crate) fn keeping_most(
    check: &mut Asking<'_, '_>,
    type_: Value,
    answered: &[Held],
) -> Stopping<Option<Held>> {
    Ok(match most(check, (type_, &[]), (answered, None))? {
        Most::One(held) => Some(held),
        Most::None | Most::Several => None,
    })
}

/// The live token of the former of `type_`, not answered already and not
/// the value given, whose parts that differ from `type_` with `opened`
/// open are among those of every other.
pub fn most(
    check: &mut Asking<'_, '_>,
    (type_, opened): (Value, &[Vec<u32>]),
    (answered, given): (&[Held], Option<luminus_rules::Local>),
) -> Stopping<Most> {
    let Some(former) = crate::token_requests::token_head(check, type_)? else {
        return Ok(Most::None);
    };
    let mut candidates: Vec<(Held, Vec<Vec<u32>>)> = Vec::new();
    for (_, held) in crate::unify::live_held(check)? {
        if Some(held.local) == given
            || answered
                .iter()
                .any(|answer| answer.local == held.local && answer.path == held.path)
            || crate::token_requests::token_head(check, held.type_)?.as_ref() != Some(&former)
        {
            continue;
        }
        let differ = differing(check, type_, opened, held.type_)?;
        candidates.push((held, differ));
    }
    let none = candidates.is_empty();
    let mut best = covering(candidates);
    Ok(match best.len() {
        1 => Most::One(best.swap_remove(0)),
        0 if none => Most::None,
        _ => Most::Several,
    })
}

/// The candidates whose parts that differ are among those of every
/// other: those that keep the most.
pub fn covering<T>(candidates: Vec<(T, Vec<Vec<u32>>)>) -> Vec<T> {
    let covers = |small: &[Vec<u32>], large: &[Vec<u32>]| {
        small
            .iter()
            .all(|path| large.iter().any(|other| path.starts_with(other)))
    };
    let best: Vec<bool> = (0..candidates.len())
        .map(|one| {
            (0..candidates.len()).all(|other| covers(&candidates[one].1, &candidates[other].1))
        })
        .collect();
    candidates
        .into_iter()
        .zip(best)
        .filter_map(|((candidate, _), best)| best.then_some(candidate))
        .collect()
}

/// The parts at which `other` differs from `type_` with `opened` open,
/// compared from the top: the former is the same, each argument is kept
/// where it converts, compared in turn where both are one head called on
/// arguments, and opened otherwise.
pub fn differing(
    check: &mut Asking<'_, '_>,
    type_: Value,
    opened: &[Vec<u32>],
    other: Value,
) -> Stopping<Vec<Vec<u32>>> {
    let mut found = Vec::new();
    let (Some(mine), Some(theirs)) = (arguments(check, type_)?, arguments(check, other)?) else {
        return Ok(found);
    };
    for (at, (mine, theirs)) in mine.into_iter().zip(theirs).enumerate() {
        differ(check, (mine, theirs), vec![at as u32], opened, &mut found)?;
    }
    Ok(found)
}

// tidy(decides converts_with_parts_open): the parts that differ where paths meet open
fn differ(
    check: &mut Asking<'_, '_>,
    (mine, theirs): (Value, Value),
    path: Vec<u32>,
    opened: &[Vec<u32>],
    found: &mut Vec<Vec<u32>>,
) -> Stopping<()> {
    if opened.iter().any(|open| path.starts_with(open)) {
        return Ok(());
    }
    if check.converts_with_parts_open(mine, theirs)? {
        return Ok(());
    }
    if same_head(check, mine, theirs)?
        && let (Some(left), Some(right)) = (arguments(check, mine)?, arguments(check, theirs)?)
    {
        for (at, pair) in left.into_iter().zip(right).enumerate() {
            let mut deeper = path.clone();
            deeper.push(at as u32);
            check.nested(|check| differ(check, pair, deeper, opened, found))?;
        }
        return Ok(());
    }
    found.push(path);
    Ok(())
}

/// The arguments of a former, a constructor or a declared member called
/// on them, read before any definition in it is unfolded, a list written
/// as a literal read as its constructor (`as_written`); none for any
/// other value.
// tidy(decides shape): where paths meet a type is read before any definition in it unfolds
pub fn arguments(check: &mut Asking<'_, '_>, value: Value) -> Stopping<Option<Vec<Value>>> {
    let value = as_written(check, value)?;
    let Some((_, Some(arguments))) = check.typing().shape(value)?.0.member_applied() else {
        return Ok(None);
    };
    let mut values = Vec::with_capacity(arguments.count() as usize);
    for position in 0..arguments.count() {
        values.push(
            check
                .checker
                .rules
                .converting()
                .argument_at(arguments, position)?,
        );
    }
    Ok(Some(values))
}

/// A value as its head is read where paths meet: a list written as a
/// literal is the constructor it stands for, whose items are its
/// arguments (`language/syntax.md`, Where paths meet, Parts that differ).
pub fn as_written(check: &mut Asking<'_, '_>, value: Value) -> Stopping<Value> {
    Ok(check.typing().list_as_constructor(value)?)
}

/// Whether two values are one former, constructor or declared member.
// tidy(decides shape): where paths meet a type is read before any definition in it unfolds
fn same_head(check: &mut Asking<'_, '_>, one: Value, other: Value) -> Stopping<bool> {
    let (one, other) = (as_written(check, one)?, as_written(check, other)?);
    let Some((left, _)) = check.typing().shape(one)?.0.member_applied() else {
        return Ok(false);
    };
    let Some((right, _)) = check.typing().shape(other)?.0.member_applied() else {
        return Ok(false);
    };
    Ok(crate::shapes::same_member(&left, &right))
}

/// The types of the binders of the head of a value called on `values`,
/// each under the values before it.
pub fn argument_types(
    check: &mut Asking<'_, '_>,
    value: Value,
    values: &[Value],
) -> Stopping<Vec<Value>> {
    let forced = as_written(check, value)?;
    let Some(declared) = check.checker.rules.writing().head_type(forced)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let mut telescope = check.checker.rules.converting().telescope(declared)?;
    let mut types = Vec::with_capacity(values.len());
    for &value in values {
        if telescope.given() >= telescope.count() {
            break;
        }
        types.push(check.checker.rules.converting().parameter(&telescope)?);
        crate::unify::give_fitted(check, &mut telescope, value)?;
    }
    Ok(types)
}
