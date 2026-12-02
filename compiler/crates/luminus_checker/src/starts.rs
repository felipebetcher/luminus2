//! A write that starts a constructor (`language/memory.md`, A variant in
//! a cell): `mutable p.dereference = .D(f = e, g = .Uninitialized);`.
//!
//! The write asks the whole access to the cell, emptied or forgettable,
//! as any write of the whole cell. It cuts it at `.D` (`pieces::cut_at`):
//! the shell keeps `.D` (`kept = .Some(n)`) and each field in the program
//! comes out as an empty access; the rules' cut is the store of the tag
//! (`luminus_rules`, `cells.rs`, `stated_kept`). Then each field given a
//! value is written through its own access, in order. The cell is mended
//! where its whole is asked (`luminus_checker_tokens`, `mend.rs`): `.D` of what the cells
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
//! An erased or `tracked` field given a value in the write has no cell:
//! its value is bound with no name, and the mend of the shell of the start
//! takes it where it is in scope (`luminus_checker_tokens`, `mend.rs`, `Logs::started`), a
//! token as the piece of its field, which the cut of the empty cell did
//! not give.
//!
//! A cell of an array is started the same way, at the address of the
//! element (`places::element_written`): the whole access to the cell is
//! cut down from the access to the array, and the array is mended from
//! the cell mended from its shell (`luminus_checker_tokens`, `sliced.rs`).
//!
//! Time: O(the entries of the write), each field one write.

use luminus_diagnostics::{Code, Message};
use luminus_names::names::Constructor;
use luminus_reduced::{Expression, Name, Node, Postfix, Statement};
use luminus_rules::terms::ConstructorNumber;
use luminus_rules::{Typed, Value};

use crate::layer::Walking;
use luminus_checker_state::checker::{Stopping, node as at_node};

/// The start of a constructor where the value written to the cell at
/// `at` is a constructor with an entry `.Uninitialized`: true where it
/// was written so, false where the write is any other.
pub(crate) fn started(
    check: &mut Walking<'_>,
    item: Node,
    at: &Typed,
    value: Node,
) -> Stopping<bool> {
    let Some((name, entries)) = constructor_entries(check.state.statement(), value) else {
        return Ok(false);
    };
    let statement = check.state.statement();
    let mut given = Vec::with_capacity(entries.len());
    let mut empty = false;
    for entry in entries {
        let entry = statement.entry(entry);
        let Some(field) = entry.name else {
            return Ok(false);
        };
        let uninitialized = is_uninitialized(check.state.statement(), entry.value);
        // A field written a start is started in its own cell
        // (`places::write_cell`).
        empty |= uninitialized || is_start(check.state.statement(), entry.value);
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
    let (_, shell) = luminus_checker_tokens::pieces::cut_at(check, item, &held, Some(constructor))?;
    let mut given_in_scope = Vec::new();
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
                // An erased or `tracked` field has no cell: its value comes
                // into scope with no name, and the mend takes it for that
                // field where it is in scope, checked against the fields as
                // they are then, a token as the piece of its field too.
                let Value::Local(local) = crate::statements::bind_unnamed(check, value, None)?
                else {
                    return Err(luminus_rules::Wrong::malformed().into());
                };
                given_in_scope.push((number, local));
            }
        }
    }
    if !given_in_scope.is_empty() {
        check.state.started(shell, given_in_scope);
    }
    Ok(true)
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
    check: &mut Walking<'_>,
    item: Node,
    name: Name,
    declared_type: Node,
    value: Node,
) -> Stopping<bool> {
    if check.position_here().erased() {
        return Ok(false);
    }
    let (mark, constant, type_node) = crate::constructors::marked_type(check, declared_type);
    if mark.is_some() || constant {
        return Ok(false);
    }
    let typed = luminus_rules::Typing::part_apart(check, |check| {
        crate::expression::written_type(check, type_node)
    })?;
    let held = check.value(&typed)?;
    check.given_up(typed);
    if check.class_of(held)?.in_program != luminus_rules::Answer::Yes {
        return Ok(false);
    }
    let at = crate::cells::bind_empty(check, item, name, held)?;
    let address = check.variable(luminus_rules::Fresh::NEW, at)?;
    let started = started(check, item, &address, value)?;
    check.given_up(address);
    if !started {
        return Err(luminus_rules::Wrong::malformed().into());
    }
    Ok(true)
}

/// The constructor a value written is, by its name or none for `.(...)`,
/// and its entries; none where it is no constructor called.
fn constructor_entries(statement: Statement<'_>, value: Node) -> Option<(Option<Name>, Vec<Node>)> {
    match statement.expression(value) {
        Expression::Operand { primary, postfixes } => {
            let Expression::Constructor { name } = statement.expression(primary) else {
                return None;
            };
            let postfixes: Vec<Node> = postfixes.collect();
            let [call] = postfixes[..] else {
                return None;
            };
            match statement.postfix(call) {
                Postfix::Call(entries) => Some((name, entries.collect())),
                Postfix::Field(_)
                | Postfix::Dereference
                | Postfix::Pointer
                | Postfix::Break
                | Postfix::Index(_)
                | Postfix::Constructor
                | Postfix::Error => None,
            }
        }
        Expression::Name(_)
        | Expression::Literal { .. }
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::FunctionType { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => None,
    }
}

/// Whether an entry is written `.Uninitialized`.
fn is_uninitialized(statement: Statement<'_>, value: Node) -> bool {
    let named = |node: Node| match statement.expression(node) {
        Expression::Constructor { name: Some(name) } => statement.text(name) == "Uninitialized",
        Expression::Name(_)
        | Expression::Literal { .. }
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::Operand { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::FunctionType { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => false,
    };
    match statement.expression(value) {
        Expression::Operand { primary, postfixes } => postfixes.count() == 0 && named(primary),
        Expression::Name(_)
        | Expression::Literal { .. }
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::FunctionType { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => named(value),
    }
}

/// The number of the constructor of the cell type `of` the write names:
/// by its name, or the one of a record for `.(...)`.
fn constructor_number(
    check: &mut Walking<'_>,
    of: Value,
    name: Option<Name>,
) -> Stopping<Option<ConstructorNumber>> {
    let Some((mentioned, _)) = luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::WhereTheStepStands,
        of,
    )?
    else {
        return Ok(None);
    };
    let Some(constructors) = check
        .state
        .constructors(mentioned.block, mentioned.member)
        .map(<[luminus_names::names::Constructor]>::to_vec)
    else {
        return Ok(None);
    };
    let statement = check.state.statement();
    Ok(match name {
        None => (constructors.len() == 1).then_some(ConstructorNumber::ONLY),
        Some(name) => Constructor::numbered(&constructors, Some(statement.text(name))),
    })
}

/// The whole access to the cell at `address`, emptied: LUS4018 where no
/// access is there, LUS4019 where it is less than the whole.
fn whole_empty(
    check: &mut Walking<'_>,
    item: Node,
    of: Value,
    address: Value,
) -> Stopping<luminus_checker_asking::token_requests::Held> {
    let empty = luminus_checker_tokens::pieces::content(check, of, None)?;
    let Some(part) = luminus_checker_tokens::address::access_part_at(check, item, address)? else {
        return Err(check.state.error_found_by(
            Code::NoAccessHere,
            "memory.md",
            at_node(item),
            Message::new("no access to this cell is in scope"),
        ));
    };
    let type_ = luminus_checker_tokens::moves::memory_value(
        check,
        luminus_names::role_table::Role::Access,
        &[of, address, empty, part],
    )?
    .ok_or(luminus_rules::Wrong::malformed())?;
    if !luminus_checker_asking::heads::is_whole(check, type_, part)? {
        return Err(check.state.error_found_by(
            Code::AccessNotWhole,
            "memory.md",
            at_node(item),
            Message::new("a write of the whole cell asks its whole access"),
        ));
    }
    match luminus_checker_tokens::found(check, item, type_)? {
        Some(held) => Ok(held),
        None => Err(check.state.error_found_by(
            Code::NoAccessHere,
            "memory.md",
            at_node(item),
            Message::new("no access to this cell is in scope"),
        )),
    }
}
