//! A record is its fields (`language/memory.md`, Records): `mutable
//! v.field = e;` of a local with no address writes that field alone. The
//! value written is bound with no name, and the local keeps beside it the
//! fields written since: a path `v.field` reads the one written, or the
//! field of the local as it was; a use of `v` whole is the constructor
//! over its fields as they are then, checked in one go and bound in front
//! of the statement under the name `v`, so a field whose type names
//! another may be written after it and the error, if any, is at the whole
//! use.
//!
//! Time: O(1) for a write beside its value, and O(the fields) for a use
//! whole after writes.

use luminus_diagnostics::{Code, Message};
use luminus_kernel::{Fresh, Local, Typed, Value};
use luminus_syntax::{Node, Token};
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab, node as at_node, token as at_token};
use crate::expression::Operand;

/// A field of a local written since it was bound: the local, the field
/// by its number, and the local that holds what was written with its
/// place in the scope, where it still stands.
pub(crate) struct Written {
    of: Local<Unknown>,
    field: u32,
    held: Local<Unknown>,
    at: usize,
}

/// The fields written of a local that still stand in scope.
fn written_of(check: &Ck<'_>, local: Local<Unknown>) -> Vec<(u32, Local<Unknown>)> {
    let run = check.run();
    run.logs
        .written_fields
        .iter()
        .filter(|written| {
            written.of == local
                && run
                    .scope
                    .get(written.at)
                    .is_some_and(|entry| entry.local == Value::Local(written.held))
        })
        .map(|written| (written.field, written.held))
        .collect()
}

/// The local that holds what was written to a field of a local; none
/// where the field was not written.
pub(crate) fn field_read(
    check: &Ck<'_>,
    local: Local<Unknown>,
    field: u32,
) -> Option<Local<Unknown>> {
    written_of(check, local)
        .into_iter()
        .rev()
        .find(|&(at, _)| at == field)
        .map(|(_, held)| held)
}

/// The number of a field of a local's record by its name; none where its
/// type has no such field.
pub(crate) fn field_number(
    check: &mut Ck<'_>,
    local: Local<Unknown>,
    name: Token,
) -> Elab<Option<u32>> {
    let type_ = check.local_type(local);
    let Some((_, signs)) = crate::expression::field_signs(check, type_)? else {
        return Ok(None);
    };
    let written = check.run().statement.token_text(name);
    Ok(signs
        .iter()
        .position(|sign| sign.name.as_deref() == Some(written))
        .map(|number| number as u32))
}

/// Whether fields of a local were written since it was bound.
pub(crate) fn any_written(check: &Ck<'_>, local: Local<Unknown>) -> bool {
    !written_of(check, local).is_empty()
}

/// The number of a field of a record by its name, and the type the field
/// has under the fields before it as they are now.
fn field_of(
    check: &mut Ck<'_>,
    local: Local<Unknown>,
    name: Token,
) -> Elab<Option<(u32, Value<Unknown>)>> {
    let type_ = check.local_type(local);
    let Some((fields, signs)) = crate::expression::field_signs(check, type_)? else {
        return Ok(None);
    };
    let written = check.run().statement.token_text(name);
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
            Some(held) => Value::Local(held),
            None => check.field_of(Value::Local(local), field)?,
        };
        check.give(&mut telescope, current)?;
    }
    Ok(Some((number as u32, check.parameter(&telescope)?)))
}

/// `mutable v.field = e;` of a local with no address.
pub(crate) fn field_written(
    check: &mut Ck<'_>,
    item: Node,
    local: Local<Unknown>,
    field: Token,
    value: Node,
) -> Elab<()> {
    if crate::unify::private_constructor(check, check.local_type(local))? {
        return Err(check.run_mut().error(
            Code::TokensOpenedOutsideModule,
            at_token(field),
            Message::new("the module of this record does not export its constructor: a function of the module writes it"),
        ));
    }
    let Some((number, type_)) = field_of(check, local, field)? else {
        return Err(check.run_mut().error(
            Code::NoSuchField,
            at_token(field),
            Message::new("no field of this name is written: the local holds no record that has it"),
        ));
    };
    let held = crate::expression::bind_unnamed(check, value, Some(type_))?;
    let Value::Local(held) = held else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let at = check.run().scope.len() - 1;
    check.run_mut().logs.written_fields.push(Written {
        of: local,
        field: number,
        held,
        at,
    });
    let _ = item;
    Ok(())
}

/// A use whole of a local whose fields were written: the constructor
/// over its fields as they are, bound in front of the statement under
/// its name, which then stands for it. None where no field was written.
pub(crate) fn whole<'s>(
    check: &mut Ck<'s>,
    node: Node,
    name: &'s str,
    local: Local<Unknown>,
) -> Elab<Option<Local<Unknown>>> {
    let written = written_of(check, local);
    if written.is_empty() {
        return Ok(None);
    }
    let type_ = check.local_type(local);
    let Some((fields, _)) = crate::expression::field_signs(check, type_)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let mut parts = Vec::with_capacity(fields.count);
    for field in 0..fields.count as u32 {
        let part = match written.iter().rev().find(|&&(at, _)| at == field) {
            Some(&(_, held)) => check.walked_apart(|check| check.variable(Fresh::NEW, held))?,
            None => check.walked_apart(|check| {
                let whole = check.variable(Fresh::NEW, local)?;
                crate::expression::field_written(check, whole, field)
            })?,
        };
        parts.push(Operand::Walked { node, part });
    }
    let began = check.began();
    let built = crate::expression::record_of(check, node, type_, parts)?;
    let Some(bound) = crate::front::bound_named(check, node, &began, built, name)? else {
        return Err(check.run_mut().error(
            Code::OperatorCannotBeUsed,
            at_node(node),
            Message::new("a record whose fields were written is used whole here, and no statement stands to bind it in front"),
        ));
    };
    check
        .run_mut()
        .logs
        .written_fields
        .retain(|written| written.of != local);
    Ok(Some(bound))
}

/// The part a name stands for where it is used whole: the local, or the
/// record of its fields where some were written.
pub(crate) fn used_whole<'s>(
    check: &mut Ck<'s>,
    node: Node,
    name: &'s str,
    local: Local<Unknown>,
) -> Elab<Typed<Unknown>> {
    let local = whole(check, node, name, local)?.unwrap_or(local);
    Ok(check.variable(Fresh::NEW, local)?)
}
