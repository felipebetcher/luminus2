//! The two moves of a view as the search writes them
//! (`language/memory.md`, Views; `luminus_kernel`, `cell_views.rs`): an
//! access to a cell of a some-type taken at a view of its address, and
//! back. Each is a statement in front of the one in work, as a cut is
//! (`pieces.rs`): the kernel's rule takes the token and gives the access
//! of the type stated, which is written here and which the rule checks.
//!
//! Into the view, by a request at the view of a cell whose access is in
//! scope (`address.rs`, `cut_down`): an empty cell at any values, a full
//! one only at the values its content packs, which the search reads
//! before it writes the move. A view is valid while an access states it:
//! once the cell holds a value packed at other values, a use of the
//! viewed address finds no access (LUS4018), and so does one where the
//! access to the cell was cut. Back from the view, the access at the
//! some-type holds the values packed with the value, or is empty: a
//! request at a cell of a some-type, and a mend that asks one, take a
//! token at a view of it back (`viewed_back`).
//!
//! Time: O(the binders of the some-type) a move, and O(the accesses of
//! the class of the address) to find the token back.

use super::*;
use crate::addresses::{Address, Step};
use luminus_kernel::ViewedPart;

/// An access to a cell of a some-type taken at the view `view` of its
/// address: an empty cell at any values, a full one only at the values
/// its content packs. None where the access is neither.
pub(super) fn into_view(
    check: &mut Elaborator<'_>,
    node: Node,
    held: &Held,
    view: Value,
) -> Elab<Option<Held>> {
    let Some([some, _, content, part]) = check.access_parts(held.type_)? else {
        return Ok(None);
    };
    let Some((_, values)) = check.view_of(view)? else {
        return Ok(None);
    };
    let value_type = check.view_binder(some, &values)?;
    let viewed = match crate::heads::content_value(
        check,
        crate::shapes::Stands::WhereTheStepStands,
        content,
    )? {
        Some(None) => crate::pieces::content(check, value_type, None)?,
        Some(Some(packed)) => {
            for (position, &given) in values.iter().enumerate() {
                let field = check.field_of(packed, position as u32)?;
                if !check.converts_as_it_stands(field, given)? {
                    return Ok(None);
                }
            }
            let value = check.field_of(packed, values.len() as u32)?;
            crate::pieces::content(check, value_type, Some(value))?
        }
        _ => return Ok(None),
    };
    let stated = memory_value(check, Role::Access, &[value_type, view, viewed, part])?
        .ok_or(luminus_kernel::Wrong::Malformed)?;
    moved(check, node, held, stated, true).map(Some)
}

/// The access at the cell of a some-type `target` taken back from a
/// token at a view of it, where one is in scope: its content the values
/// of the view packed with the value, or empty. None where none is.
pub(super) fn viewed_back(
    check: &mut Elaborator<'_>,
    node: Node,
    target: &Address,
) -> Elab<Option<Held>> {
    // The addresses of the accesses and of the shells in scope at a view
    // of the target: an access there, or one mended there from its
    // pieces, is taken back.
    let mut views = Vec::new();
    for role in [Role::Access, Role::Shell] {
        let Some(head) = role_head(check, role) else {
            continue;
        };
        let (live, _) = at_class(check, (&head, None), target.root)?;
        for held in live {
            let at = match role {
                Role::Access => check.access_parts(held.type_)?.map(|[_, at, ..]| at),
                _ => check.shell_parts(held.type_)?.map(|[_, at, ..]| at),
            };
            let Some(at) = at else {
                continue;
            };
            let mut read = crate::addresses::read(check, at)?;
            if !matches!(read.steps.pop(), Some(Step::View(_))) {
                continue;
            }
            if matches!(
                crate::addresses::relation(check, node, target, &read)?,
                crate::addresses::Relation::Same
            ) {
                views.push(at);
            }
        }
    }
    let Some(access) = role_head(check, Role::Access) else {
        return Ok(None);
    };
    for at in views {
        let read = crate::addresses::read(check, at)?;
        let Some(held) = piece_at(check, node, &read, (None, &access))? else {
            continue;
        };
        let Some([_, _, content, part]) = check.access_parts(held.type_)? else {
            continue;
        };
        let Some((of, values)) = check.view_of(at)? else {
            continue;
        };
        let Some(pointer) = check.type_of_value(of)? else {
            continue;
        };
        let Some(some) = check.pointed(pointer)? else {
            continue;
        };
        let back = match crate::heads::content_value(
            check,
            crate::shapes::Stands::WhereTheStepStands,
            content,
        )? {
            Some(None) => crate::pieces::content(check, some, None)?,
            Some(Some(value)) => {
                let mut fields = values;
                fields.push(value);
                let packed = crate::unify::tuple_at(check, some, &fields)?;
                crate::pieces::content(check, some, Some(packed))?
            }
            None => continue,
        };
        let stated = memory_value(check, Role::Access, &[some, of, back, part])?
            .ok_or(luminus_kernel::Wrong::Malformed)?;
        return moved(check, node, &held, stated, false).map(Some);
    }
    Ok(None)
}

/// The move of a view, `into` it or back, of the token `held`, giving
/// the access `stated`, written in front of the statement in work.
fn moved(
    check: &mut Elaborator<'_>,
    node: Node,
    held: &Held,
    stated: Value,
    into: bool,
) -> Elab<Held> {
    let Some(statement) = crate::front::statement_began(check) else {
        return Err(no_room(check, node));
    };
    let token = token_walked(check, held)?;
    let made = crate::front::write_in_front(check, statement, token, |check, token| {
        let began = check.began();
        let mut token = Some(token);
        let step = check.viewed(Fresh::NEW, into);
        let moved = crate::parts::driven(check, step, |check, part, _| match part {
            ViewedPart::Type => Ok(check.written_typed(stated)?),
            ViewedPart::Token => Ok(token.take().ok_or(luminus_kernel::Wrong::Malformed)?),
        })?;
        crate::front::opened(check, node, &began, moved, 1)
    })?;
    match made.as_deref() {
        Some(&[local]) => held_local(check, local),
        _ => Err(no_room(check, node)),
    }
}
