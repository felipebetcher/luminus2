//! A write that starts a constructor (`language/memory.md`, A variant in
//! a cell): `mutable p.dereference = .D(f = e, g = .Uninitialized);`.
//!
//! The write asks the whole access to the cell, emptied or forgettable,
//! as any write of the whole cell. It cuts it at `.D` (`pieces::cut_at`):
//! the shell keeps `.D` (`kept = .Some(n)`) and each field in the program
//! comes out as an empty access; the kernel's cut is the store of the tag
//! (`luminus_kernel`, `cells.rs`, `stated_kept`). Then each field given a
//! value is written through its own access, in order. The cell is mended
//! where its whole is asked (`tokens/mend.rs`): `.D` of what the cells
//! hold, `.Uninitialized` where all are empty, LUS4005 for an empty cell
//! beside a full one. A record is started the same way, by its one
//! constructor, `.(...)` where it has no name.
//!
//! Not written yet: a field given `.Uninitialized` at a depth below the
//! fields of `.D`, an erased or `tracked` field given a value in the
//! write, a local with no cell and a cell of an array started so.
//!
//! Time: O(the entries of the write), each field one write.

use luminus_diagnostics::{Code, Message};
use luminus_kernel::{Shape, Typed, Value};
use luminus_syntax::{Expression, Node, Postfix, Token};

use crate::elaboration::{Elab, Elaborator, node as at_node};

/// The start of a constructor where the value written to the cell at
/// `at` is a constructor with an entry `.Uninitialized`: true where it
/// was written so, false where the write is any other.
pub(crate) fn started(
    check: &mut Elaborator<'_>,
    item: Node,
    at: &Typed,
    value: Node,
) -> Elab<bool> {
    let Some((name, entries)) = constructor_entries(check, value) else {
        return Ok(false);
    };
    let statement = check.elaboration.statement;
    let mut given = Vec::with_capacity(entries.len());
    let mut empty = false;
    for entry in entries {
        let entry = statement.entry(entry);
        let Some(field) = entry.name else {
            return Ok(false);
        };
        let uninitialized = is_uninitialized(check, entry.value);
        empty |= uninitialized;
        given.push((field, entry.value, uninitialized));
    }
    if !empty {
        return Ok(false);
    }
    let Some(of) = check.pointed(at.type_())? else {
        return Ok(false);
    };
    let Some(constructor) = constructor_number(check, of, name)? else {
        return Ok(false);
    };
    let address = check.value(at)?;
    let held = whole_empty(check, item, of, address)?;
    crate::pieces::cut_at(check, item, &held, Some(constructor))?;
    for (field, value, uninitialized) in given {
        if uninitialized {
            continue;
        }
        let at = check.written_typed(address)?;
        match crate::cells::field_of(check, item, at, field, Some(constructor))? {
            crate::cells::Field::Cell(field_at) => {
                crate::places::write_cell(check, item, field_at, value, false)?;
            }
            crate::cells::Field::Content(..) => {
                return Err(crate::expression::not_built(
                    check,
                    value,
                    "an erased or `tracked` field given in a write that starts a constructor",
                    "memory.md#a-variant-in-a-cell",
                ));
            }
        }
    }
    Ok(true)
}

/// The constructor a value written is, by its name or none for `.(...)`,
/// and its entries; none where it is no constructor called.
fn constructor_entries(check: &Elaborator<'_>, value: Node) -> Option<(Option<Token>, Vec<Node>)> {
    let statement = check.elaboration.statement;
    match statement.expression(value) {
        Expression::UnnamedConstructor { entries } => Some((None, entries.collect())),
        Expression::Operand { primary, postfixes } => {
            let Expression::Constructor { name } = statement.expression(primary) else {
                return None;
            };
            let postfixes: Vec<Node> = postfixes.collect();
            let [call] = postfixes[..] else {
                return None;
            };
            match statement.postfix(call) {
                Postfix::Call(entries) => Some((Some(name), entries.collect())),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Whether an entry is written `.Uninitialized`.
fn is_uninitialized(check: &Elaborator<'_>, value: Node) -> bool {
    let statement = check.elaboration.statement;
    let named = |node: Node| match statement.expression(node) {
        Expression::Constructor { name } => statement.token_text(name) == "Uninitialized",
        _ => false,
    };
    match statement.expression(value) {
        Expression::Operand { primary, postfixes } => postfixes.count() == 0 && named(primary),
        _ => named(value),
    }
}

/// The number of the constructor of the cell type `of` the write names:
/// by its name, or the one of a record for `.(...)`.
fn constructor_number(
    check: &mut Elaborator<'_>,
    of: Value,
    name: Option<Token>,
) -> Elab<Option<u32>> {
    let weak = check.weak_head(of)?;
    let (Shape::Rigid(mentioned, _), _) = check.shape(weak)? else {
        return Ok(None);
    };
    let Some(constructors) = check
        .elaboration
        .constructors(mentioned.block, mentioned.member)
        .map(<[crate::names::Constructor]>::to_vec)
    else {
        return Ok(None);
    };
    let statement = check.elaboration.statement;
    Ok(match name {
        None => (constructors.len() == 1).then_some(0),
        Some(name) => {
            let written = statement.token_text(name);
            constructors
                .iter()
                .position(|constructor| constructor.name.as_deref() == Some(written))
                .map(|number| number as u32)
        }
    })
}

/// The whole access to the cell at `address`, emptied: LUS4018 where no
/// access is there, LUS4019 where it is less than the whole.
fn whole_empty(
    check: &mut Elaborator<'_>,
    item: Node,
    of: Value,
    address: Value,
) -> Elab<crate::tokens::Held> {
    let empty = crate::pieces::content(check, of, None)?;
    let Some(part) = crate::tokens::access_part_at(check, address)? else {
        return Err(check.elaboration.error_found_by(
            Code::NoAccessHere,
            "memory.md",
            at_node(item),
            Message::new("no access to this cell is in scope"),
        ));
    };
    let type_ = crate::tokens::memory_value(
        check,
        crate::roles::Role::Access,
        &[of, address, empty, part],
    )?
    .ok_or(luminus_kernel::Wrong::Malformed)?;
    if !check.is_whole(type_, part)? {
        return Err(check.elaboration.error_found_by(
            Code::AccessNotWhole,
            "memory.md",
            at_node(item),
            Message::new("a write of the whole cell asks its whole access"),
        ));
    }
    match crate::tokens::found(check, item, type_)? {
        Some(held) => Ok(held),
        None => Err(check.elaboration.error_found_by(
            Code::NoAccessHere,
            "memory.md",
            at_node(item),
            Message::new("no access to this cell is in scope"),
        )),
    }
}
