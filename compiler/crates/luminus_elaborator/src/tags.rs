//! A `match` on an address (`language/syntax.md`, A `match` on an
//! address): the scrutinee is the value in the cell, read for its tag
//! through a token at the cell and taken apart where it lies.
//!
//! The token is the access at the address, at any part, or, with none,
//! the shell of a cut there (`language/memory.md`, A variant in a cell);
//! a token no use on the path spent. Its content is `.Initialized(v)`, and
//! the scrutinee is the kernel's `Primitive::Tag` of the token and `v`,
//! whose value is `v`: each branch refines `v`, and with it the token's
//! type, so the access states `.C(fields)` there and `p.f` names a field
//! of `.C` (`cells.rs`, `field`). The kernel checks that the token looks
//! at the cell holding `v` and, for a shell, that no field covers the
//! tag (`luminus_kernel`, `tags.rs`).
//!
//! Time: O(the tokens at the root of the address), each compared once.

use luminus_diagnostics::{Code, Message};
use luminus_kernel::{Fresh, Shape, TagPart, Typed, Value};
use luminus_syntax::Node;

use crate::elaboration::{Elab, Elaborator, node as at_node};
use crate::tokens::Held;

/// The scrutinee of a `match` on the address `typed`, of a `Pointer(T)`
/// with `T` a `type`: the value in the cell read for its tag, and that
/// value; none where `typed` is no such address.
pub(crate) fn in_cell(
    check: &mut Elaborator<'_>,
    node: Node,
    typed: &Typed,
) -> Elab<Option<(Typed, Value)>> {
    let Some(of) = check.pointed(typed.type_())? else {
        return Ok(None);
    };
    if !check.has_constructors(of)? {
        return Ok(None);
    }
    let address = check.value(typed)?;
    let Some((held, content)) = token_at(check, address)? else {
        return Err(check.elaboration.error_found_by(
            Code::NoAccessHere,
            "memory.md",
            at_node(node),
            Message::new(
                "a `match` on an address reads the tag through the access to the cell, or the shell of its cut, and none is in scope",
            ),
        ));
    };
    // Through a shell, the tag is read where no field covers it: not at
    // the niche shape, whose tag is in the bytes of a field the cut gave
    // away (`language/memory.md`, A variant in a cell).
    if check.shell_parts(held.type_)?.is_some() && !check.tag_outside_fields(of)? {
        return Err(check.elaboration.error_found_by(
            Code::NoAccessHere,
            "memory.md",
            at_node(node),
            Message::new(
                "the access to the cell is cut, and its layout keeps the tag in the bytes of a field: with no access, the tag is read through the shell only where no field covers it, as `#[tag(u8)]` on the type keeps it",
            ),
        ));
    }
    let Some(Some(value)) = crate::heads::content_value(check, content)? else {
        return Err(check.elaboration.error_found_by(
            Code::ReadOfCellNotFull,
            "memory.md",
            at_node(node),
            Message::new("the cell holds no value here: a `match` on its address reads a value"),
        ));
    };
    // No branch could say which constructor the cell holds of a value
    // that is not a name, a path or a constructor.
    let weak = check.weak_head(value)?;
    if !matches!(
        check.shape(weak)?.0,
        Shape::Local(_) | Shape::Neutral(_) | Shape::Rigid(..)
    ) {
        return Err(check.elaboration.error_found_by(
            Code::MatchOnTypeWithoutConstructors,
            "syntax.md#match",
            at_node(node),
            Message::new("the cell holds a value no branch can name"),
        ));
    }
    // A part of its own, which the rows place where the split takes it.
    let tag = check.walked_apart(|check| {
        let step = check.tag(Fresh::NEW);
        crate::parts::driven(check, step, |check, part, _| match part {
            TagPart::Type => Ok(check.written_typed(of)?),
            TagPart::Token => crate::tokens::written(check, &held),
            TagPart::Value => Ok(check.written_typed(value)?),
        })
    })?;
    Ok(Some((tag, value)))
}

/// The token a tag at `address` is read through, with its content: the
/// access there, or else the shell of a cut there; none where neither is
/// in scope unspent.
fn token_at(check: &mut Elaborator<'_>, address: Value) -> Elab<Option<(Held, Value)>> {
    let Value::Local(root) = crate::addresses::root(check, address)? else {
        return Ok(None);
    };
    let mut shell = None;
    for token in crate::unify::tokens_at(check, crate::addresses::Root::Local(root))? {
        if crate::unify::spent_whole(check, token.local, &token.path, token.type_)?.is_some() {
            continue;
        }
        let (at, content, is_access) = match (
            check.access_parts(token.type_)?,
            check.shell_parts(token.type_)?,
        ) {
            (Some([_, at, content, _]), _) => (at, content, true),
            (None, Some([_, at, content, ..])) => (at, content, false),
            (None, None) => continue,
        };
        if !check.converts_as_it_stands(at, address)? {
            continue;
        }
        let held = Held {
            local: token.local,
            path: token.path,
            type_: token.type_,
        };
        if is_access {
            return Ok(Some((held, content)));
        }
        shell.get_or_insert((held, content));
    }
    Ok(shell)
}
