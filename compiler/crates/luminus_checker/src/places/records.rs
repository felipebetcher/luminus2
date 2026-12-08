//! A record is its fields (`language/memory.md`, Records): `mutable
//! v.field = e;` of a local with no address writes that field alone, and
//! `mutable v.field.inner = e;` writes `field` with the record it holds,
//! its `inner` the value and each other field as it is, at any depth. The
//! value written is bound with no name, and the local keeps beside it the
//! fields written since: a path `v.field` reads the one written, or the
//! field of the local as it was; a use of `v` whole is the constructor
//! over its fields as they are then, checked in one go and bound in front
//! of the statement under the name `v`, so a field whose type names
//! another may be written after it and the error, if any, is at the whole
//! use. A field no write gave is as it was, but an erased one whose type
//! changed, which is decided at the fields as they are, by the rule the
//! mend runs (`luminus_checker_tokens`, `pieces.rs`, `unwritten`): dependent fields are replaced
//! one after another.
//!
//! The fields written and the locals used whole are logs that only grow,
//! as every log an attempt may be open over is: a local used whole is
//! noted, and its writes stand no more.
//!
//! Time: O(1) for a write beside its value, O(the fields) for a use
//! whole after writes, and for a read of a field, the writes and the
//! locals used whole of the statement's scope.

use crate::walk::root::Walking;
use luminus_abstract_syntax::{Name, Node};
use luminus_checker_asking::operands::Operand;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{Stopping, name as at_name, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_diagnostics::{Code, Message};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::TypingReads;
use luminus_rules::{Fresh, Local, Nesting, Typed, Value};

/// A field of a local written since it was bound: the local, the field
/// by its number, and the local that holds what was written with its
/// place in the scope, where it still stands.
struct Written {
    of: Local,
    field: u32,
    held: Local,
    at: usize,
}

luminus_structures::parts! {
    /// The fields written of the locals with no address, a part of the
    /// walk's root: each write, and the locals used whole after fields of
    /// theirs were written, whose writes stand no more. Logs that only
    /// grow, as every log an attempt may be open over.
    #[derive(Default)]
    pub(crate) struct FieldsWritten, pub(crate) FieldsWrittenMark {
        written: luminus_checker_state::logs::Appended<Written>,
        used_whole: luminus_checker_state::logs::Appended<Local>,
    }
}

/// The fields written of a local that still stand in scope.
fn written_of(check: &Walking<'_>, local: Local) -> Vec<(u32, Local)> {
    check
        .fields_written
        .written
        .iter()
        .filter(|written| {
            written.of == local
                && !check.fields_written.used_whole.contains(&local)
                && check
                    .checker
                    .scope
                    .entries()
                    .get(written.at)
                    .is_some_and(|entry| entry.local == written.held)
        })
        .map(|written| (written.field, written.held))
        .collect()
}

/// The local that holds what was written to a field of a local; none
/// where the field was not written.
pub(super) fn field_read(check: &Walking<'_>, local: Local, field: u32) -> Option<Local> {
    written_of(check, local)
        .into_iter()
        .rev()
        .find(|&(at, _)| at == field)
        .map(|(_, held)| held)
}

/// The number of a field of a local's record by its name; none where its
/// type has no such field.
pub(super) fn field_number(
    check: &mut Checker<'_>,
    local: Local,
    name: Name,
) -> Stopping<Option<u32>> {
    let type_ = check.rules.local_type(local);
    let Some((_, signs)) = luminus_checker_report::printer::field_signs(check, type_)? else {
        return Ok(None);
    };
    let written = check.here.statement().text(name);
    Ok(signs
        .iter()
        .position(|sign| sign.name.as_deref() == Some(written))
        .map(|number| number as u32))
}

/// Whether fields of a local were written since it was bound.
pub(super) fn any_written(check: &Walking<'_>, local: Local) -> bool {
    !written_of(check, local).is_empty()
}

/// The number of a field of a record by its name, and the type the field
/// has under the fields before it as they are now.
fn field_of(check: &mut Walking<'_>, local: Local, name: Name) -> Stopping<Option<(u32, Value)>> {
    let type_ = check.checker.rules.local_type(local);
    let Some((fields, signs)) =
        luminus_checker_report::printer::field_signs(&mut check.checker, type_)?
    else {
        return Ok(None);
    };
    let written = check.checker.here.statement().text(name);
    let Some(number) = signs
        .iter()
        .position(|sign| sign.name.as_deref() == Some(written))
    else {
        return Ok(None);
    };
    let Some(mut telescope) = fields.telescope else {
        return Ok(None);
    };
    for field in 0..number as u32 {
        let current = match field_read(check, local, field) {
            Some(held) => Value::local(held),
            None => check.typing().field_of(Value::local(local), field)?,
        };
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, current)?;
    }
    Ok(Some((
        number as u32,
        check.checker.rules.converting().parameter(&telescope)?,
    )))
}

/// `mutable v.field = e;` of a local with no address.
fn field_written(
    check: &mut Walking<'_>,
    item: Node,
    local: Local,
    field: Name,
    value: Node,
) -> Stopping<()> {
    let type_ = check.checker.rules.local_type(local);
    if luminus_checker_asking::unify::private_constructor(&mut check.asking(), type_)? {
        return Err(check.checker.error_found_by(
            Code::TokensOpenedOutsideModule,
            "memory.md#the-cut",
            at_name(field),
            Message::new("the module of this record does not export its constructor: a function of the module writes it"),
        ));
    }
    let Some((number, type_)) = field_of(check, local, field)? else {
        return Err(check.checker.error_found_by(
            Code::NoSuchField,
            "memory.md",
            at_name(field),
            Message::new("no field of this name is written: the local holds no record that has it"),
        ));
    };
    let held = crate::blocks::binding::bind_unnamed(check, value, Some(type_))?;
    let at = check.checker.scope.entries().len() - 1;
    check.fields_written.written.push(Written {
        of: local,
        field: number,
        held,
        at,
    });
    let _ = item;
    Ok(())
}

/// `mutable v.f.g... = e;` of a local with no address, through records
/// held in its fields: the first field is written with the record of the
/// second, built of its fields as they are and the one written, and so
/// on down. O(the fields of the records the path crosses).
pub(super) fn path_written(
    check: &mut Walking<'_>,
    item: Node,
    local: Local,
    fields: &[Name],
    value: Node,
) -> Stopping<()> {
    let [first, ref rest @ ..] = fields[..] else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    if rest.is_empty() {
        return field_written(check, item, local, first, value);
    }
    let type_ = check.checker.rules.local_type(local);
    if luminus_checker_asking::unify::private_constructor(&mut check.asking(), type_)? {
        return Err(private(&mut check.checker, first));
    }
    let Some((number, type_)) = field_of(check, local, first)? else {
        return Err(no_field(&mut check.checker, first));
    };
    // What the first field holds now: the value written to it, or the
    // field of the local as it was.
    let (base, path) = match field_read(check, local, number) {
        Some(held) => (held, Vec::new()),
        None => (local, vec![number]),
    };
    let rest = rest.to_vec();
    let mut walk =
        |check: &mut Walking<'_>| rebuilt(check, item, (base, &path), type_, &rest, value);
    let held = crate::blocks::binding::bind_walked_value(check, item, &mut walk)?;
    let at = check.checker.scope.entries().len() - 1;
    check.fields_written.written.push(Written {
        of: local,
        field: number,
        held,
        at,
    });
    Ok(())
}

/// The value `base` holds along `steps`, each field announced before
/// what it is read of is written, as the walk reads `base.a.b`: a use
/// of `base` is read through its fields. One level of the thread's
/// stack for each field of the path.
fn read_along(check: &mut Walking<'_>, base: Local, steps: &[u32]) -> Stopping<Typed> {
    let Some((&last, before)) = steps.split_last() else {
        return Ok(check.typing().variable(Fresh::NEW, base)?);
    };
    luminus_checker_tokens::call::checked::field_written(
        check,
        |check| check.nested(|check| read_along(check, base, before)),
        last,
    )
}

/// The record of type `type_` that `base` holds along `path`, with the
/// field `fields` names written: the value, or, where more fields
/// follow, the record it holds rebuilt the same way.
fn rebuilt(
    check: &mut Walking<'_>,
    node: Node,
    (base, path): (Local, &[u32]),
    type_: Value,
    fields: &[Name],
    value: Node,
) -> Stopping<Typed> {
    let [first, ref rest @ ..] = fields[..] else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    if luminus_checker_asking::unify::private_constructor(&mut check.asking(), type_)? {
        return Err(private(&mut check.checker, first));
    }
    let Some((record, signs)) =
        luminus_checker_report::printer::field_signs(&mut check.checker, type_)?
    else {
        return Err(no_field(&mut check.checker, first));
    };
    let written = check.checker.here.statement().text(first);
    let Some(position) = signs
        .iter()
        .position(|sign| sign.name.as_deref() == Some(written))
    else {
        return Err(no_field(&mut check.checker, first));
    };
    let Some(mut telescope) = record.telescope else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    // The record as it is, read along the path where a field is asked.
    let along = |check: &mut Walking<'_>, field: u32| -> Stopping<Typed> {
        let mut steps = path.to_vec();
        steps.push(field);
        read_along(check, base, &steps)
    };
    let whole = path.iter().try_fold(Value::local(base), |at, &step| {
        check.typing().field_of(at, step)
    })?;
    let mut parts = Vec::with_capacity(record.count);
    for field in 0..record.count as u32 {
        let field_type = check.checker.rules.converting().parameter(&telescope)?;
        let part = if field as usize != position {
            luminus_rules::Typing::part_apart(check, |check| along(check, field))?
        } else if rest.is_empty() {
            luminus_rules::Typing::part_apart(check, |check| {
                let type_ = check.checker.rules.writing().written_typed(field_type)?;
                let expected = check.typing().as_expected(&type_)?;
                Ok::<_, luminus_checker_state::checker::Stop>(crate::walk::entries::check_against(
                    check, value, expected,
                )?)
            })?
        } else {
            let mut inner = path.to_vec();
            inner.push(field);
            // One level of the thread's stack for each field of the path.
            luminus_rules::Typing::part_apart(check, |check| {
                check.nested(|check| rebuilt(check, node, (base, &inner), field_type, rest, value))
            })?
        };
        parts.push(Operand::Walked { node, part });
        let given = check.typing().field_of(whole, field)?;
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, given)?;
    }
    crate::construction::constructors::record_of(check, node, type_, parts)
}

fn private(check: &mut Checker<'_>, field: Name) -> luminus_checker_state::checker::Stop {
    check.error_found_by(
        Code::TokensOpenedOutsideModule,
        "memory.md#the-cut",
        at_name(field),
        Message::new("the module of this record does not export its constructor: a function of the module writes it"),
    )
}

fn no_field(check: &mut Checker<'_>, field: Name) -> luminus_checker_state::checker::Stop {
    check.error_found_by(
        Code::NoSuchField,
        "memory.md",
        at_name(field),
        Message::new("no field of this name is written: the local holds no record that has it"),
    )
}

/// A use whole of a local whose fields were written: the constructor
/// over its fields as they are, bound in front of the statement under
/// its name, which then stands for it. None where no field was written.
pub(crate) fn whole<'s>(
    check: &mut Walking<'s>,
    node: Node,
    name: &'s str,
    local: Local,
) -> Stopping<Option<Local>> {
    let written = written_of(check, local);
    if written.is_empty() {
        return Ok(None);
    }
    let type_ = check.checker.rules.local_type(local);
    let Some((fields, signs)) =
        luminus_checker_report::printer::field_signs(&mut check.checker, type_)?
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    // The type of each field at the fields as they are now, and as they
    // were when the local was bound: two telescopes, as a telescope given
    // a value writes its frame.
    let Some((before, _)) =
        luminus_checker_report::printer::field_signs(&mut check.checker, type_)?
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let (mut now, mut was) = (fields.telescope, before.telescope);
    let mut parts = Vec::with_capacity(fields.count);
    for field in 0..fields.count as u32 {
        let (Some(now), Some(was)) = (&mut now, &mut was) else {
            return Err(luminus_rules::Wrong::malformed().into());
        };
        let type_now = check.checker.rules.converting().parameter(now)?;
        let type_was = check.checker.rules.converting().parameter(was)?;
        let as_it_was = check.typing().field_of(Value::local(local), field)?;
        let (part, value) = match written.iter().rev().find(|&&(at, _)| at == field) {
            Some(&(_, held)) => (
                luminus_rules::Typing::part_apart(check, |check| {
                    check.typing().variable(Fresh::NEW, held)
                })?,
                Value::local(held),
            ),
            None => {
                let mark = signs.get(field as usize).and_then(|sign| sign.mark);
                match luminus_checker_tokens::moves::mend::pieces::unwritten(
                    &mut check.asking(),
                    mark,
                    type_now,
                    Some(type_was),
                )? {
                    luminus_checker_tokens::moves::mend::pieces::Unwritten::AsItWas => (
                        luminus_rules::Typing::part_apart(check, |check| {
                            luminus_checker_tokens::call::checked::field_written(
                                check,
                                |check| Ok(check.typing().variable(Fresh::NEW, local)?),
                                field,
                            )
                        })?,
                        as_it_was,
                    ),
                    // A hole the end of the statement decides, as one the
                    // source writes, blamed at the whole use.
                    luminus_checker_tokens::moves::mend::pieces::Unwritten::Decided => {
                        let part = luminus_rules::Typing::part_apart(check, |check| {
                            let typed = check.checker.rules.writing().written_typed(type_now)?;
                            let expected = check.typing().as_expected(&typed)?;
                            let role = luminus_checker_state::unknowns::Purpose::Hole;
                            let (_, hole) = luminus_checker_asking::unify::unknown_at(
                                check.checker(),
                                expected,
                                at_node(node),
                                role,
                            )?;
                            Ok::<_, luminus_checker_state::checker::Stop>(hole)
                        })?;
                        let value = check.typing().value(&part)?;
                        (part, value)
                    }
                }
            }
        };
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), now, value)?;
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), was, as_it_was)?;
        parts.push(Operand::Walked { node, part });
    }
    let began = check.checker.rules.counting().began();
    let built = crate::construction::constructors::record_of(check, node, type_, parts)?;
    let Some(bound) = crate::front::bound_in_front::bound_named(check, node, began, built, name)?
    else {
        return Err(crate::front::bound_in_front::no_statement_takes(
            check.checker(),
            node,
            "a record whose fields were written, used whole where no statement stands in front",
            "memory.md#records",
        ));
    };
    check.fields_written.used_whole.push(local);
    Ok(Some(bound))
}

/// The part a name stands for where it is used whole: the local, or the
/// record of its fields where some were written.
pub(crate) fn used_whole<'s>(
    check: &mut Walking<'s>,
    node: Node,
    name: &'s str,
    local: Local,
) -> Stopping<Typed> {
    let local = whole(check, node, name, local)?.unwrap_or(local);
    Ok(check.typing().variable(Fresh::NEW, local)?)
}
