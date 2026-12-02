//! A label: the code after a part that jumps out of itself
//! (`language/values.md`, `loop`, The translation).
//!
//! A block, `match` or `loop` that jumps out of itself and is the whole
//! value of its statement is the entry of a label bound in front of the
//! statement: its ends call the label with what it writes, its value and
//! what is used once after it, and the rest of the sequence is the
//! label's body (`label`). One inside an expression is the entry of a
//! label the same way, bound in front of its statement in the order the
//! statement runs: the terms of the statement written before it are
//! raised under the label's parameters (`front.rs`), and the rest of the
//! statement is the start of the label's body. A statement form that
//! takes the value of a part that jumps out of itself some other way than
//! by a name, as a pattern does, joins `label` where it walks it.
//!
//! Not read yet: a token given back in the entry of a label, which does
//! not reach the label's body.
//!
//! Time: O(the names handed to the label) for its signature, and one
//! statement in front. Space: one entry for the entry's ends.

use luminus_reduced::{Expression, Node};
use luminus_rules::{BinderPart, DefaultPart, Expected, Fresh, Typed, Value};

use crate::expression::check_against;
use crate::layer::Walking;
use crate::loops::{InWork, Recursive, calls_a_loop, handed_locals, not_a_jump};
use crate::writes::{Ends, begin_ends, end_ends, places_of, read_after, type_of, written_locals};
use luminus_checker_asking::heads::Handed;
use luminus_checker_asking::heads::Rebinding;
use luminus_checker_asking::heads::WriterLevel;
use luminus_checker_asking::heads::standing;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_tokens::checked::{stand_at, unknown_type};

/// The rule of a statement that binds a label, from its type to its name
/// bound, driven: `written` walks the type in the position the rule
/// entered (`luminus_rules`, `join.rs`).
pub(crate) fn label_bound<'s>(
    check: &mut Walking<'s>,
    sequence: &mut luminus_rules::InAttempt<luminus_rules::Sequence>,
    written: impl FnOnce(&mut Walking<'s>) -> Stopping<Typed>,
) -> Stopping<luminus_rules::InAttempt<luminus_rules::LabelBinding>> {
    let declaring = check.label_begins(Fresh::NEW, sequence, None)?;
    let written = written(check)?;
    let typed = declaring.answer(check, written)?;
    let typed = luminus_checker_asking::unify::next(check, typed)?;
    Ok(typed.bound(check, sequence)?)
}

/// The end of the rule of a statement that binds a label, driven: its
/// entry compared with the type of the sequence, then its parameters
/// bound, each named as `names` says, and the rest of the sequence
/// opened as its body. The answer is the parameters.
pub(crate) fn label_ended(
    check: &mut Walking<'_>,
    sequence: &mut luminus_rules::InAttempt<luminus_rules::Sequence>,
    binding: luminus_rules::InAttempt<luminus_rules::LabelBinding>,
    entry: Typed,
    names: &[Option<&str>],
) -> Stopping<Vec<Value>> {
    let entry = binding.entry(check, entry)?;
    let entry = luminus_checker_asking::unify::next(check, entry)?;
    let interned: Vec<Option<luminus_rules::terms::Name>> = names
        .iter()
        .map(|name| name.map(|name| check.rules.name(name)))
        .collect();
    Ok(entry.ends(check, sequence, &interned)?)
}

/// Whether a part is a block, a `match` or a `loop` whose syntax calls a
/// loop in work around it: a jump out of the part. O(the nodes of the
/// part).
pub(crate) fn jumps_out(check: &Walking<'_>, node: Node) -> bool {
    let statement = check.state.statement();
    matches!(
        statement.expression(node),
        Expression::Block { .. } | Expression::Match { .. } | Expression::Loop { .. }
    ) && calls_a_loop(check, node)
}

/// The locals of the scope a part writes that are read after it, and
/// those used once that are named after it in the body of the innermost
/// loop in work or that the loop hands on: what a label after the part
/// takes, since its body reads nothing used once from before it
/// (`luminus_rules`, `join.rs`). Such a name is the loop's, so every
/// end of the loop hands it on. O(the forms around the part, and the log
/// of the places of each name).
fn handed_to_label<'s>(
    check: &mut Walking<'s>,
    node: Node,
) -> Stopping<(Vec<&'s str>, Vec<Handed<'s>>)> {
    let written = written_locals(check, node)?;
    let written = read_after(check, node, &written)?;
    let run = &mut check.below.state;
    let statement = run.statement();
    // A call of the loop in work after the part passes all it writes
    // and carries.
    let Some((until, handed, also)) = check.frames.last::<InWork>().map(|in_work| {
        (
            in_work.node,
            in_work.written.clone(),
            in_work
                .carried
                .iter()
                .copied()
                .filter(|handed| !handed.cell)
                .collect::<Vec<_>>(),
        )
    }) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let (places, _) = check
        .statement_walk
        .name_places
        .get_or_insert_with(|| places_of(statement));
    let end = |node: Node| crate::writes::end(statement, node);
    let (from, to) = (end(node), end(until));
    let mut after: Vec<&'s str> = places
        .iter()
        .filter(|(_, places)| {
            let first = places.partition_point(|&place| place < from);
            places.get(first).is_some_and(|&place| place < to)
        })
        .map(|(name, _)| *name)
        .chain(handed)
        .collect();
    after.sort_unstable();
    after.dedup();
    let carried = handed_locals(check, after, &also, &written, false)?;
    Ok((written, carried))
}

/// A part that jumps out of itself, the whole value of its statement,
/// with code after it (`language/values.md`, `loop`, The translation):
/// the code after it, to the end of its sequence, is a label bound in
/// front of the statement, whose entry is the part. An end of the part
/// that does not jump calls the label with what the part writes, its
/// value and what is used once after it; the label's parameters are
/// those names from then on, and the part is its value. So the code
/// after the part is the rest of the same sequence, and nothing nests
/// for the number of such parts. `declared` is the type of the value,
/// where the statement writes one.
pub(crate) fn label<'s>(
    check: &mut Walking<'s>,
    node: Node,
    declared: Option<Expected>,
) -> Stopping<Typed> {
    let (written, carried) = handed_to_label(check, node)?;
    let value = match declared {
        Some(declared) => declared,
        None => {
            let typed = unknown_type(check, at_node(node))?;
            check.as_expected(&typed)?
        }
    };
    let declared_value = value;
    let in_front =
        luminus_checker_tokens::in_front::with_sequence(check, (), |check, writing, ()| {
            // The sequence stands at an end of a part in work, whose jumps stand
            // at the ends of the part.
            let at = writing.ends.zip(writing.sequence.expected());
            let Some((outer, result)) = at else {
                return Err(not_a_jump(check, node));
            };
            // The entry is checked against a type of its own, which the type of
            // the sequence solves, so that its ends are told from any other.
            let own = unknown_type(check, at_node(node))?;
            let own = check.as_expected(&own)?;
            let statement = writing.statement.clone();
            let kind = check.position_here().kind();
            let names: Vec<Option<&'s str>> = written
                .iter()
                .map(|name| Some(*name))
                .chain([None])
                .chain(carried.iter().map(|handed| handed.name))
                .collect();
            let mut bound = Vec::with_capacity(names.len());
            let outcome = luminus_checker_tokens::in_front::write_in_front(
                check,
                statement,
                (),
                |check, ()| {
                    let binding = label_bound(check, &mut writing.sequence, |check| {
                        label_signature(
                            check,
                            kind,
                            (&written, &carried),
                            value.type_(),
                            result.type_(),
                        )
                    })?;
                    // The label is a name of the sequence with no name of the source.
                    check.state.enter(None, binding.name());
                    luminus_checker_asking::woken::fits(
                        check,
                        own.type_(),
                        result.type_(),
                        at_node(node),
                    )?;
                    let depth = check.state.scope().len();
                    let ends = begin_ends(
                        check,
                        node,
                        Ends {
                            result: own,
                            written: written.clone(),
                            carried: carried.clone(),
                            value: value.type_(),
                            label: match binding.name() {
                                Value::Local(local) => Some((local, outer)),
                                Value::Sort(..)
                                | Value::FunctionType(_)
                                | Value::Function(_)
                                | Value::Rigid(_)
                                | Value::TupleType(_)
                                | Value::Tuple(_)
                                | Value::Constructed(_)
                                | Value::Unknown(_)
                                | Value::Neutral(_)
                                | Value::Suspended(_)
                                | Value::Over(_)
                                | Value::Literal(_) => None,
                            },
                            depth,
                            meeting: None,
                            tails: Vec::new(),
                        },
                    );
                    // The entry is a body of its own, where what it binds in front
                    // stands.
                    let entry = luminus_checker_tokens::in_front::body(
                        check,
                        (own, Some(ends.place())),
                        |check| check_against(check, node, own),
                    );
                    end_ends(check, ends)?;
                    let entry = entry?;
                    let parameters =
                        label_ended(check, &mut writing.sequence, binding, entry, &names)?;
                    bound.extend(names.iter().copied().zip(parameters));
                    Ok::<_, Stop>(())
                },
            );
            for (field, (name, local)) in bound.iter().enumerate() {
                match field.checked_sub(written.len() + 1) {
                    Some(at) => {
                        writing.entered_standing_for(check, *name, *local, carried[at].origin)
                    }
                    None => {
                        writing.entered(check, *name, *local);
                    }
                }
            }
            outcome?;
            Ok::<_, Stop>(bound)
        });
    let luminus_checker_tokens::in_front::InFront::Written(bound) = in_front else {
        return Err(not_a_jump(check, node));
    };
    let bound = bound?;
    stand_at(check, at_node(node));
    let Some(&(_, Value::Local(value))) = bound.get(written.len()) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let parameter = check.variable(Fresh::NEW, value)?;
    luminus_checker_tokens::checked::checked(check, node, parameter, declared_value)
}

/// The function type of a label: what its part writes and is used once
/// after it at their types, and its value, to the type of its sequence.
fn label_signature<'s>(
    check: &mut Walking<'s>,
    kind: luminus_rules::terms::Kind,
    (written, carried): (&[&'s str], &[Handed<'s>]),
    value: Value,
    result: Value,
) -> Stopping<Typed> {
    let mut given: Vec<(Option<&'s str>, Value)> = Vec::new();
    for name in written {
        given.push((Some(*name), type_of(check, name)?));
    }
    given.push((None, value));
    for &handed in carried {
        let local = standing(check, handed)?;
        given.push((handed.name, check.local_type(local)));
    }
    let rebinding = Rebinding::of(check, written, true, carried)?;
    let level = WriterLevel::now(check);
    let typed = luminus_checker_asking::function_drivers::function_type_driven(
        check,
        given.len(),
        Some(kind),
        (None, None),
        |check, position, _| {
            let (name, type_) = given[position];
            let type_ = rebinding.written(check, type_, level, position)?;
            let name = name.map(|name| check.rules.name(name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark: None,
                constant: false,
                type_,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, position, local| check.state.enter(given[position].0, local),
        |check, _| Ok(check.written_typed(result)?),
    );
    Ok(typed?.0)
}

/// The join point a label names, where no local bound since hides it.
pub(crate) fn label_join(check: &Walking<'_>, name: &str) -> Option<luminus_rules::Local> {
    let run = &check.below.state;
    let (_, recursive) = check
        .frames
        .iter::<Recursive>()
        .find(|(_, recursive)| recursive.label == Some(name))?;
    match run.find_depth(name) {
        Some(depth) if depth >= recursive.depth => None,
        _ => Some(recursive.join),
    }
}
