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
//! `[.Uninitialized; n]` written into a cell of an array, or bound to a
//! local, is a start with nothing to store: the cell is asked whole and
//! emptied, and left so (`emptied`). A field given it is started so in
//! its own cell.
//!
//! A cell of an array is started the same way, at the address of the
//! element (`place::element_written`): the whole access to the cell is
//! cut down from the access to the array, and the array is mended from
//! the cell mended from its shell (`luminus_checker_tokens`, `sliced.rs`).
//!
//! Time: O(the entries of the write), each field one write.

use crate::walk::root::Walking;
use luminus_abstract_syntax::{Name, Node, Statement};
use luminus_checker_state::checker::{Stopping, node as at_node};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_tokens::view::Tokens;
use luminus_checker_unification::view::HoldsAsking;
use luminus_diagnostics::{Code, Message};
use luminus_names::names::Constructor;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ReadsCountKept;
use luminus_rules::terms::ConstructorNumber;
use luminus_rules::{Typed, Value};

/// The start of a constructor where the value written to the cell at
/// `at` is a constructor with an entry `.Uninitialized`: true where it
/// was written so, false where the write is any other.
pub(super) fn started(
    check: &mut Walking<'_>,
    item: Node,
    at: &Typed,
    value: Node,
) -> Stopping<bool> {
    if let Some(repeated) = empty_array(check.checker.here.statement(), value) {
        return emptied(check, item, at, value, repeated);
    }
    let Some((name, entries)) = constructor_entries(check.checker.here.statement(), value) else {
        return Ok(false);
    };
    let statement = check.checker.here.statement();
    let mut given = Vec::with_capacity(entries.len());
    let mut empty = false;
    for entry in entries {
        let entry = statement.entry(entry);
        let Some(field) = entry.name else {
            return Ok(false);
        };
        let uninitialized = is_uninitialized(check.checker.here.statement(), entry.value);
        // A field written a start is started in its own cell
        // (`place::write_cell`).
        empty |= uninitialized || is_start(check.checker.here.statement(), entry.value);
        given.push((field, entry.value, uninitialized));
    }
    if !empty {
        return Ok(false);
    }
    let Some(of) = check.typing().pointed(at.type_())? else {
        return Ok(false);
    };
    let Some(constructor) = constructor_number(&mut check.asking(), of, name)? else {
        return Ok(false);
    };
    let address = check.typing().value(at)?;
    let held = whole_empty(&mut check.tokens(), item, of, address)?;
    let (_, shell) = luminus_checker_tokens::moves::mend::pieces::cut_at(
        &mut check.tokens(),
        item,
        &held,
        Some(constructor),
    )?;
    let mut given_in_scope = Vec::new();
    for (field, value, uninitialized) in given {
        if uninitialized {
            continue;
        }
        let at = check.checker.rules.writing().written_typed(address)?;
        match crate::places::cells::field_of(check, item, at, field, Some(constructor))? {
            crate::places::cells::Field::Cell(field_at) => {
                crate::places::place::write_cell(check, item, field_at, value, false)?;
            }
            crate::places::cells::Field::Content(number, at) => {
                check.typing().given_up(at);
                // An erased or `tracked` field has no cell: its value comes
                // into scope with no name, and the mend takes it for that
                // field where it is in scope, checked against the fields as
                // they are then, a token as the piece of its field too.
                let local = crate::blocks::binding::bind_unnamed(check, value, None)?;
                given_in_scope.push((number, local));
            }
        }
    }
    if !given_in_scope.is_empty() {
        check.checker.scope.started(shell, given_in_scope);
    }
    Ok(true)
}

/// `[.Uninitialized; n]` written into a cell of `Array(T, m)`: the cell
/// asked whole and emptied, as a write asks it, and left so, its access
/// in scope; nothing is stored (`language/compilation.md`, What each form
/// becomes). The literal is read as where nothing runs, the list of `n`
/// empty cells seen as the array, which owes that `n` is `m`
/// (`arrays::repeated_cells`); that reading writes no term. False, with
/// nothing done, where the cell holds no array.
fn emptied(
    check: &mut Walking<'_>,
    item: Node,
    at: &Typed,
    value: Node,
    (empty, count): (Node, Node),
) -> Stopping<bool> {
    let Some(of) = check.typing().pointed(at.type_())? else {
        return Ok(false);
    };
    let Some(array) =
        luminus_checker_unification::library::array_type(&mut check.asking().checker.rules, of)?
    else {
        return Ok(false);
    };
    luminus_rules::Typing::aside(check, |check| {
        let cells = crate::places::arrays::repeated_cells(check, value, empty, count, array)?;
        check.typing().given_up(cells);
        Ok::<_, luminus_checker_state::checker::Stop>(())
    })?;
    let address = check.typing().value(at)?;
    whole_empty(&mut check.tokens(), item, of, address)?;
    Ok(true)
}

/// Whether a value written is a start: `[.Uninitialized; n]`, or a
/// constructor called with an entry written `.Uninitialized`, or with an
/// entry that is a start itself, at any depth. A loop over the entries,
/// each read once.
// tidy(ends): the entries as written, a tree
pub fn is_start(statement: Statement<'_>, value: Node) -> bool {
    let mut values = vec![value];
    while let Some(value) = values.pop() {
        if empty_array(statement, value).is_some() {
            return true;
        }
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
    if check.checker.rules.count_kept().position_here().erased() {
        return Ok(false);
    }
    let (mark, constant, type_node) =
        crate::construction::constructors::marked_type(check, declared_type);
    if mark.is_some() || constant {
        return Ok(false);
    }
    let typed = luminus_rules::Typing::part_apart(check, |check| {
        crate::walk::entries::written_type(check, type_node)
    })?;
    let held = check.typing().value(&typed)?;
    check.typing().given_up(typed);
    if check.checker.rules.converting().class_of(held)?.in_program != luminus_rules::Answer::Yes {
        return Ok(false);
    }
    let at = crate::places::cells::bind_empty(check, item, name, held)?;
    let address = check.typing().variable(luminus_rules::Fresh::NEW, at)?;
    let started = started(check, item, &address, value)?;
    check.typing().given_up(address);
    if !started {
        return Err(luminus_rules::Wrong::malformed().into());
    }
    Ok(true)
}

/// The constructor a value written is, by its name or none for `.(...)`,
/// and its entries; none where it is no constructor called.
fn constructor_entries(statement: Statement<'_>, value: Node) -> Option<(Option<Name>, Vec<Node>)> {
    let (primary, entries) = statement.called_once(value)?;
    let name = statement.expression(primary).constructor()?;
    Some((name, entries.collect()))
}

/// The item and the count of a value written `[.Uninitialized; n]`.
fn empty_array(statement: Statement<'_>, value: Node) -> Option<(Node, Node)> {
    statement
        .expression(value)
        .repeated()
        .filter(|&(item, _)| is_uninitialized(statement, item))
}

/// Whether an entry is written `.Uninitialized`.
fn is_uninitialized(statement: Statement<'_>, value: Node) -> bool {
    statement
        .expression(value)
        .constructor()
        .flatten()
        .is_some_and(|name| statement.text(name) == "Uninitialized")
}

/// The number of the constructor of the cell type `of` the write names:
/// by its name, or the one of a record for `.(...)`.
fn constructor_number(
    check: &mut luminus_checker_unification::view::Asking<'_, '_>,
    of: Value,
    name: Option<Name>,
) -> Stopping<Option<ConstructorNumber>> {
    let Some((mentioned, _)) = luminus_checker_unification::shapes::called(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::WhereTheStepStands,
        of,
    )?
    else {
        return Ok(None);
    };
    let Some(constructors) = check
        .checker
        .members
        .constructors(mentioned.block, mentioned.member)
        .map(<[luminus_names::names::Constructor]>::to_vec)
    else {
        return Ok(None);
    };
    let statement = check.checker.here.statement();
    Ok(match name {
        None => (constructors.len() == 1).then_some(ConstructorNumber::ONLY),
        Some(name) => Constructor::numbered(&constructors, Some(statement.text(name))),
    })
}

/// The whole access to the cell at `address`, emptied: LUS4018 where no
/// access is there, LUS4019 where it is less than the whole. Where the
/// hypotheses in scope contradict, the contradiction answers, at the part
/// of the access there or else the whole (`language/tokens.md`, Where the
/// hypotheses contradict), and the start cuts it as it cuts a token.
fn whole_empty(
    check: &mut Tokens<'_, '_>,
    item: Node,
    of: Value,
    address: Value,
) -> Stopping<luminus_checker_unification::token_requests::Held> {
    let empty =
        luminus_checker_tokens::moves::mend::pieces::content(&mut check.asking(), item, of, None)?;
    let access = luminus_names::role_table::Role::Access;
    let part = match luminus_checker_tokens::search::address::access_part_at(check, item, address)?
    {
        // An access in scope is of the member that plays `Access`.
        Some(part) => Some((part, check.checker.members.proved(access, access)?)),
        None if luminus_checker_tokens::search::contradiction::contradicts(check, item)? => {
            let part = luminus_checker_tokens::moves::whole_part(&mut check.asking(), item)?;
            let played = check.checker.needed(
                access,
                at_node(item),
                "the whole access a contradiction answers with",
            )?;
            Some((part, played))
        }
        None => None,
    };
    let Some((part, access)) = part else {
        return Err(check.checker.error_found_by(
            Code::NoAccessHere,
            "memory.md",
            at_node(item),
            Message::new("no access to this cell is in scope"),
        ));
    };
    let type_ = luminus_checker_unification::library::applied(
        &mut check.asking(),
        access,
        &[of, address, empty, part],
    )?;
    if !luminus_checker_unification::heads::is_whole(&mut check.asking(), type_, part)? {
        return Err(check.checker.error_found_by(
            Code::AccessNotWhole,
            "memory.md",
            at_node(item),
            Message::new("a write of the whole cell asks its whole access"),
        ));
    }
    match luminus_checker_tokens::search::found(check, item, type_)? {
        Some(held) => Ok(held),
        None => Err(check.checker.error_found_by(
            Code::NoAccessHere,
            "memory.md",
            at_node(item),
            Message::new("no access to this cell is in scope"),
        )),
    }
}
