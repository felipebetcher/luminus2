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
//! raised under the label's parameters (`bound_in_front.rs`), and the rest of the
//! statement is the start of the label's body. A statement form that
//! takes the value of a part that jumps out of itself some other way than
//! by a name, as a pattern does, joins `label` where it walks it.
//!
//! Not read yet: a token given back in the entry of a label, which does
//! not reach the label's body.
//!
//! Time: O(the names handed to the label) for its signature, and one
//! statement in front. Space: one entry for the entry's ends.

use crate::loops::handed::handed_locals;
use crate::loops::in_work::{InWork, calls_a_loop};
use crate::loops::jumps::not_a_jump;
use crate::loops::local_recursion::Recursive;
use crate::walk::entries::check_against;
use crate::walk::root::Walking;
use crate::writes::{Ends, begin_ends, end_ends, places_of, read_after, type_of, written_locals};
use luminus_abstract_syntax::Node;
use luminus_checker_asking::heads::{Handed, Rebinding, WriterLevel, standing};
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::call::checked::{stand_at, unknown_type};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ReadsCountKept;
use luminus_rules::TypingReads;
use luminus_rules::{BinderPart, DefaultPart, Expected, Fresh, Typed, Value};

/// The rule of a statement that binds a label, from its type to its name
/// bound, driven: `written` walks the type in the position the rule
/// entered (`luminus_rules`, `join.rs`).
pub(crate) fn label_bound<'s>(
    check: &mut Walking<'s>,
    sequence: &mut luminus_rules::InAttempt<luminus_rules::Sequence>,
    written: impl FnOnce(&mut Walking<'s>) -> Stopping<Typed>,
) -> Stopping<luminus_rules::InAttempt<luminus_rules::LabelBinding>> {
    let declaring = check.typing().label_begins(Fresh::NEW, sequence, None)?;
    let written = written(check)?;
    let typed = declaring.answer(&mut check.typing(), written)?;
    let typed = luminus_checker_asking::unify::next(&mut check.asking(), typed)?;
    Ok(typed.bound(&mut check.typing(), sequence)?)
}

/// The end of the rule of a statement that binds a label, driven: its
/// entry compared with the type of the sequence, then its parameters
/// bound, each named as `names` says, and the rest of the sequence
/// opened as its body. The answer is the parameters.
pub(crate) fn label_ended(
    check: &mut Asking<'_, '_>,
    sequence: &mut luminus_rules::InAttempt<luminus_rules::Sequence>,
    binding: luminus_rules::InAttempt<luminus_rules::LabelBinding>,
    entry: Typed,
    names: &[Option<&str>],
) -> Stopping<Vec<luminus_rules::Local>> {
    let entry = binding.entry(&mut check.typing(), entry)?;
    let entry = luminus_checker_asking::unify::next(check, entry)?;
    let interned: Vec<Option<luminus_rules::terms::Name>> = names
        .iter()
        .map(|name| name.map(|name| check.checker.rules.name(name)))
        .collect();
    Ok(entry.ends(&mut check.typing(), sequence, &interned)?)
}

/// Whether a part is a block, a `match` or a `loop` whose syntax calls a
/// loop in work around it: a jump out of the part. O(the nodes of the
/// part).
pub(crate) fn jumps_out(check: &Walking<'_>, node: Node) -> bool {
    let statement = check.checker.here.statement();
    statement.expression(node).part_with_ends().is_some() && calls_a_loop(check, node)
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
    declared: Option<Expected>,
) -> Stopping<(Vec<&'s str>, Vec<Handed<'s>>)> {
    let written = written_locals(check, node)?;
    let written = read_after(check, node, &written, declared)?;
    let statement = check.checker.here.statement();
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
    let (places, _) = check.statement_walk.name_places(|| places_of(statement));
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
    let carried = handed_locals(&mut check.tokens(), after, &also, &written, None)?;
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
// tidy(decides write_in_front): a label, whose entry is walked inside, which hands in no part
pub(crate) fn label<'s>(
    check: &mut Walking<'s>,
    node: Node,
    declared: Option<Expected>,
) -> Stopping<Typed> {
    let (written, carried) = handed_to_label(check, node, declared)?;
    let reading = crate::writes::reading(check, node, &written, declared)?;
    let value = match declared {
        Some(declared) => declared,
        None => {
            let typed = unknown_type(check.checker(), at_node(node))?;
            check.typing().as_expected(&typed)?
        }
    };
    let declared_value = value;
    let in_front =
        luminus_checker_tokens::in_front::with_sequence(check, (), |check, writing, ()| {
            // The sequence stands at an end of a part in work, whose jumps stand
            // at the ends of the part.
            let at = writing.ends.zip(writing.sequence.expected());
            let Some((outer, result)) = at else {
                return Err(not_a_jump(check.checker(), node));
            };
            // The entry is checked against a type of its own, which the type of
            // the sequence solves, so that its ends are told from any other.
            let own = unknown_type(check.checker(), at_node(node))?;
            let own = check.typing().as_expected(&own)?;
            let statement = writing.statement.clone();
            let kind = check.checker.rules.count_kept().position_here().kind();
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
                            (value.type_(), reading),
                            result.type_(),
                        )
                    })?;
                    // The label is a name of the sequence with no name of the source.
                    check.checker.scope.enter(None, binding.name());
                    luminus_checker_asking::woken::fits(
                        &mut check.asking(),
                        own.type_(),
                        result.type_(),
                        at_node(node),
                    )?;
                    let depth = check.checker.scope.entries().len();
                    let ends = begin_ends(
                        check,
                        node,
                        Ends {
                            result: own,
                            written: written.clone(),
                            carried: carried.clone(),
                            value: value.type_(),
                            reading,
                            label: Some((binding.name(), outer)),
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
                        |check| Ok(check_against(check, node, own)?),
                    );
                    end_ends(check, ends)?;
                    let entry = entry?;
                    let parameters = label_ended(
                        &mut check.asking(),
                        &mut writing.sequence,
                        binding,
                        entry,
                        &names,
                    )?;
                    bound.extend(names.iter().copied().zip(parameters));
                    Ok::<_, Stop>(())
                },
            );
            for (field, (name, local)) in bound.iter().enumerate() {
                match field.checked_sub(written.len() + 1) {
                    Some(at) => writing.entered_standing_for(
                        &mut check.tokens(),
                        *name,
                        *local,
                        carried[at].origin,
                    ),
                    None => {
                        writing.entered(&mut check.tokens(), *name, *local);
                    }
                }
            }
            outcome?;
            Ok::<_, Stop>(bound)
        });
    let luminus_checker_tokens::in_front::InFront::Written(bound) = in_front else {
        return Err(not_a_jump(check.checker(), node));
    };
    let bound = bound?;
    stand_at(check.tokens().checker, at_node(node));
    let Some(value) = bound.get(written.len()).map(|&(_, value)| value) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let parameter = check.typing().variable(Fresh::NEW, value)?;
    // The value comes out at the type of its parameter, which names what
    // the part writes as its end left it (`writes::expected_after`).
    let declared_value =
        crate::writes::expected_after(check, node, &parameter, reading, declared_value)?;
    luminus_checker_tokens::call::checked::checked(
        &mut check.tokens(),
        node,
        parameter,
        declared_value,
    )
}

/// The function type of a label: what its part writes and is used once
/// after it at their types, and its value, read over them as `reading`
/// says, to the type of its sequence.
fn label_signature<'s>(
    check: &mut Walking<'s>,
    kind: luminus_rules::terms::Kind,
    (written, carried): (&[&'s str], &[Handed<'s>]),
    (value, reading): (Value, crate::writes::Reading),
    result: Value,
) -> Stopping<Typed> {
    let mut given: Vec<(Option<&'s str>, Value)> = Vec::new();
    for name in written {
        given.push((Some(*name), type_of(check, name)?));
    }
    given.push((None, value));
    for &handed in carried {
        let local = standing(&check.checker, handed)?;
        given.push((handed.name, check.checker.rules.local_type(local)));
    }
    let rebinding = Rebinding::of(check.asking().checker, written, true, carried)?;
    let level = WriterLevel::now(&check.asking());
    let typed = luminus_checker_asking::function_drivers::function_type_driven(
        check,
        given.len(),
        Some(luminus_rules::KindStated::Given(kind)),
        (None, None),
        |check, position, _| {
            let (name, type_) = given[position];
            let open = crate::writes::value_open(reading, written.len(), position);
            let type_ = rebinding.written(&mut check.checker, type_, level, open)?;
            let name = name.map(|name| check.checker.rules.name(name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark: None,
                constant: false,
                type_,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, position, local| check.checker.scope.enter(given[position].0, local),
        |check, _| Ok(check.checker.rules.writing().written_typed(result)?),
    );
    Ok(typed?.0)
}

/// The join point a label names, where no local bound since hides it.
pub(crate) fn label_join(check: &Walking<'_>, name: &str) -> Option<luminus_rules::Local> {
    let (_, recursive) = check
        .frames
        .iter::<Recursive>()
        .find(|(_, recursive)| recursive.label == Some(name))?;
    match check.checker.scope.find_depth(name) {
        Some(depth) if depth >= recursive.depth => None,
        _ => Some(recursive.join),
    }
}
