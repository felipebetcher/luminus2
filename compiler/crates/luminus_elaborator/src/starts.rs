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
//! A binding whose value is a start, `m: T = .D(f = .Uninitialized);`,
//! gives its binder a cell, made empty and started the same way
//! (`binding`).
//!
//! A field written a start, `.D(f = .E(g = .Uninitialized))`, is started
//! in its own cell, as a write of that cell would start it.
//!
//! An erased field given a value in the write has no cell: its value is
//! bound with no name, and the mend of the shell of the start takes it
//! where it is in scope (`tokens/mend.rs`, `Logs::started`).
//!
//! A cell of an array is started the same way, at the address of the
//! element (`places::element_written`): the whole access to the cell is
//! cut down from the access to the array, and the array is mended from
//! the cell mended from its shell (`tokens/sliced.rs`).
//!
//! Not written yet: a `tracked` field given a value in the write, whose
//! token the mend would take as a piece.
//!
//! Time: O(the entries of the write), each field one write.

use luminus_diagnostics::{Code, Message};
use luminus_kernel::{Shape, Typed, Value};
use luminus_syntax::{Expression, Node, Postfix, Statement, Token};
use luminus_terms::Class;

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
    let Some((name, entries)) = constructor_entries(check.elaboration.statement, value) else {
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
        let uninitialized = is_uninitialized(check.elaboration.statement, entry.value);
        // A field written a start is started in its own cell
        // (`places::write_cell`).
        empty |= uninitialized || is_start(check.elaboration.statement, entry.value);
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
    let (_, shell) = crate::pieces::cut_at(check, item, &held, Some(constructor))?;
    let mut erased = Vec::new();
    for (field, value, uninitialized) in given {
        if uninitialized {
            continue;
        }
        let at = check.written_typed(address)?;
        match crate::cells::field_of(check, item, at, field, Some(constructor))? {
            crate::cells::Field::Cell(field_at) => {
                crate::places::write_cell(check, item, field_at, value, false)?;
            }
            crate::cells::Field::Content(number, at) => {
                check.given_up(at);
                if field_mark(check, of, constructor, number)? == Some(Class::Tracked) {
                    return Err(crate::expression::not_built(
                        check,
                        value,
                        "a `tracked` field given in a write that starts a constructor",
                        "memory.md#a-variant-in-a-cell",
                    ));
                }
                // An erased field has no cell: its value comes into scope
                // with no name, and the mend takes it for that field where
                // it is in scope, checked against the fields as they are
                // then.
                let Value::Local(local) = crate::statements::bind_unnamed(check, value, None)?
                else {
                    return Err(luminus_kernel::Wrong::Malformed.into());
                };
                erased.push((number, local));
            }
        }
    }
    if !erased.is_empty() {
        check.elaboration.logs.started.insert(shell, erased);
    }
    Ok(true)
}

/// The mark of a field of the constructor `constructor` of the cell type
/// `of`, by its number.
fn field_mark(
    check: &mut Elaborator<'_>,
    of: Value,
    constructor: u32,
    field: u32,
) -> Elab<Option<Class>> {
    let Some(record) = check.cell_record(of)? else {
        return Ok(None);
    };
    Ok(
        crate::expression::constructor_field_signs_at(check, record, constructor)?
            .and_then(|(_, signs)| signs.get(field as usize).and_then(|sign| sign.mark)),
    )
}

/// Whether a value written is a start: a constructor called with an entry
/// written `.Uninitialized`, or with an entry that is a start itself, at
/// any depth. A loop over the entries, each read once.
pub fn is_start(statement: Statement<'_>, value: Node) -> bool {
    let mut values = vec![value];
    while let Some(value) = values.pop() {
        let Some((_, entries)) = constructor_entries(statement, value) else {
            continue;
        };
        for entry in entries {
            let entry = statement.entry(entry).value;
            if is_uninitialized(statement, entry) {
                return true;
            }
            values.push(entry);
        }
    }
    false
}

/// The binding of a start, `m: T = .D(f = .Uninitialized, ...);`: the
/// binder has a cell (`language/memory.md`, A local with an address),
/// made empty, and the start writes it as a write of the whole cell does.
/// False, with nothing done, where the binder can have no cell: its type
/// marked, or of a class nothing runs, or where nothing runs; the binding
/// is then checked as any, which refuses the `.Uninitialized` entry.
pub(crate) fn binding(
    check: &mut Elaborator<'_>,
    item: Node,
    name: Token,
    declared_type: Node,
    value: Node,
) -> Elab<bool> {
    if matches!(check.standing(), luminus_kernel::Standing::Erased) {
        return Ok(false);
    }
    let (mark, constant, type_node) = crate::constructors::marked_type(check, declared_type);
    if mark.is_some() || constant {
        return Ok(false);
    }
    let typed = check.walked_apart(|check| crate::expression::written_type(check, type_node))?;
    let held = check.value(&typed)?;
    check.given_up(typed);
    if check.class_of(held)?.in_program != luminus_kernel::Answer::Yes {
        return Ok(false);
    }
    let at = crate::cells::bind_empty(check, item, name, held)?;
    let address = check.variable(luminus_kernel::Fresh::NEW, at)?;
    let started = started(check, item, &address, value)?;
    check.given_up(address);
    if !started {
        return Err(luminus_kernel::Wrong::Malformed.into());
    }
    Ok(true)
}

/// The constructor a value written is, by its name or none for `.(...)`,
/// and its entries; none where it is no constructor called.
fn constructor_entries(
    statement: Statement<'_>,
    value: Node,
) -> Option<(Option<Token>, Vec<Node>)> {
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
fn is_uninitialized(statement: Statement<'_>, value: Node) -> bool {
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
    let Some(part) = crate::tokens::access_part_at(check, item, address)? else {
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
