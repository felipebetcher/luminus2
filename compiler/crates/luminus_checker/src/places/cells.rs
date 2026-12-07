//! A local with an address (`language/memory.md`, A local with an
//! address): a binder that has a cell in the frame (`place.rs`,
//! `has_cell`), a value in no place an index is taken of, which has
//! one for its statement, and a call of `alloca` where code runs
//! (`language/library.md`, The stack), an array whose length is known
//! when the program runs.
//!
//! A cell is made by a call that gives its address, its whole access,
//! empty, and its frame mark: `cell(T)` for a type known where the
//! program is built, and the call of `alloca` itself, walked by the rule
//! of a call, for the array. From there each is the same cell, kept
//! beside its address and ended by `end_cell` with its mark, so the rules
//! read the one as the other (`luminus_rules_conversion`, `addresses.rs`, a
//! cell of the frame is read off its mark). The member that plays
//! `alloca` is found by its role, never by its name.
//!
//! Where it is bound the checker writes the value, with no name, then
//! `cell(T)` of `memory.lus`, opened into the address, the whole access,
//! empty, and the frame mark, each with no name, then the write of the
//! value into the cell, whose operand the value is: the write uses it,
//! once where it is used once. The name of the local stands for the address, and
//! the checker keeps the cell beside it (`Logs::cells`): a read by name
//! is a read of the cell (`place.rs`, `read_cell`) where code runs, and
//! the value the access in scope at the address holds where nothing runs;
//! `mutable x = e;` is `write`; `x.pointer` is the address. Each access
//! is found by the search (`luminus_checker_tokens`), which forgets a content of class
//! `free` where an empty cell is asked. At the end of the block, before
//! its value is given, each cell it bound ends, the last first, by
//! `end_cell` with its mark, which only `end_cell` takes (`Check::take`); a cell
//! of a statement ends after its statement.
//!
//! Every way a path leaves a block that bound a cell ends the cell on that
//! path, after the value of the path is named, where the path closes what
//! the scope it leaves holds (`path_end.rs`, `close`). A write opens
//! what it gives back, so the access is a local of its own, which a loop
//! carries as it is.
//!
//! A local of a `type` applied is held at the some-type that leaves out
//! its positional value parameters, but those its layout reads
//! (`some::of_cell`), its value packed: `x.pointer` is a `Pointer` of
//! that some-type, and a read goes through to the value.
//!
//! The address of a field of the record in a cell is `field_address`,
//! read off the record of the frame of the cell.
//!
//! A `T` where a `Content(T)` is expected is its `.Initialized`: a
//! constructor or a literal is walked at `T` and a name or a call whose
//! type is `T` is wrapped (`initialized`).
//!
//! Time: O(1) calls for each binding, read, write and end beside their
//! walks.

use crate::calls::written::call_written;
use crate::construction::constructors::construct_numbered;
use crate::walk::entries::{check_against, infer};
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Name, Node, TypeSource};
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::roles::Played;
use luminus_checker_tokens::call::checked::checked;
use luminus_checker_tokens::moves::mend::pieces::cell_type;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_unification::operands::Operand;
use luminus_checker_unification::view::HoldsAsking;
use luminus_diagnostics::{Code, Message};
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ReadsCountKept;
use luminus_rules::TypingReads;
use luminus_rules::{Expected, Fresh, Local, Typed, Value};

luminus_structures::parts! {
    /// The cells of the locals with an address in scope, by their
    /// address, which their name stands for: a part of the walk's root.
    #[derive(Default)]
    pub(crate) struct Cells, pub(crate) CellsMark {
        // tidy(table): no answer: the cell of each local with an address in scope
        cells: luminus_structures::TrailedMap<Local, Cell>,
    }
}

/// The cell of a local with an address, kept beside its address.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Cell {
    /// The frame mark of the cell, which its end takes.
    mark: Local,
    /// The type it holds.
    pub(crate) held: Value,
    /// Whether it is the cell of a value in no place, which ends after
    /// its statement.
    pub(crate) of_statement: bool,
}

/// Binds the local `name` to a cell in the frame that holds `initial`, a
/// local bound with no name: the cell, opened, and the write of the value.
pub(crate) fn bind<'s>(
    check: &mut Walking<'s>,
    item: Node,
    name: Name,
    initial: Local,
) -> Stopping<()> {
    let written = check.checker.here.statement().text(name);
    let held = check.checker.rules.local_type(initial);
    made(
        check,
        item,
        Some(written),
        (Some(Value::local(initial)), held),
        false,
    )
    .map(|_| ())
}

/// Binds the local `name` to a cell in the frame of type `held`, made and
/// left empty: the binding of a start (`starts.rs`, `binding`). The
/// address.
pub(super) fn bind_empty<'s>(
    check: &mut Walking<'s>,
    item: Node,
    name: Name,
    held: Value,
) -> Stopping<Local> {
    let written = check.checker.here.statement().text(name);
    made(check, item, Some(written), (None, held), false)
}

/// A value in no place that an index is taken of, in a cell of its own
/// for its statement (`language/memory.md`, Paths): the address.
pub(super) fn bind_for_statement(
    check: &mut Walking<'_>,
    node: Node,
    value: luminus_rules::Typed,
) -> Stopping<luminus_rules::Typed> {
    let held = value.type_();
    let value = check.typing().value(&value)?;
    let at = made(check, node, None, (Some(value), held), true)?;
    Ok(check.typing().variable(Fresh::NEW, at)?)
}

/// A call of `alloca` where code runs (`language/library.md`, The stack):
/// the cell of a local with an address of type `Array(T, natural(count))`,
/// made empty by the call itself, which gives what `cell` gives, the
/// address, the whole access, empty, and the frame mark, for a length
/// known when the program runs. The call is walked by the rule of a
/// call, which reads its entries; the cell is then the cell of any local
/// with an address, and ends where its scope does. Its scope is the rest
/// of the block: under `name`, as a statement of the block in work, where
/// the call is the whole value of a binding by that name; with no name,
/// in front of the statement in work, anywhere else. The address.
pub(crate) fn frame_array<'s>(
    check: &mut Walking<'s>,
    node: Node,
    name: Option<&'s str>,
    mut walk: impl FnMut(&mut Walking<'s>) -> Stopping<luminus_rules::Typed>,
) -> Stopping<Local> {
    let place = match name {
        Some(_) => Made::Statement,
        None => Made::InFront {
            of_statement: false,
        },
    };
    let (at, _) = made_by(check, node, name, &mut walk, None, place)?;
    Ok(at)
}

/// Whether a member is the one that plays `alloca`, called where code
/// runs: its call is then the cell of a local with an address. Where
/// nothing runs it is the call of an action, which the rules refuse
/// there (rule 6 of `language/theory.md`, Rules).
pub(super) fn is_frame_array(
    check: &mut Checker<'_>,
    block: &std::sync::Arc<luminus_rules::terms::Block>,
    member: luminus_rules::terms::Member,
) -> bool {
    !check.rules.count_kept().position_here().erased()
        && luminus_checker_state::roles::plays(check, Some(block), member, Role::Alloca)
}

/// The member that plays `alloca` and the entries of its call, where a
/// value is that call alone, by a name or a path, where code runs.
pub(crate) fn called_frame_array<'s>(
    check: &mut Checker<'s>,
    value: Node,
) -> Stopping<
    Option<(
        &'s std::sync::Arc<luminus_rules::terms::Block>,
        luminus_rules::terms::Member,
        luminus_abstract_syntax::Children<'s>,
    )>,
> {
    let statement = check.here.statement();
    let Some((primary, postfixes)) = statement.expression(value).operand() else {
        return Ok(None);
    };
    let Some(head) = statement.expression(primary).name() else {
        return Ok(None);
    };
    let postfixes: Vec<luminus_abstract_syntax::Postfix<'s>> =
        postfixes.map(|node| statement.postfix(node)).collect();
    let Some((entries, fields)) = postfixes
        .split_last()
        .and_then(|(last, fields)| last.call().zip(Some(fields)))
    else {
        return Ok(None);
    };
    let Some(fields) = fields
        .iter()
        .map(|postfix| postfix.field())
        .collect::<Option<Vec<Name>>>()
    else {
        return Ok(None);
    };
    let callee = match fields.is_empty() {
        true => {
            let written = statement.text(head);
            luminus_checker_state::resolve::member_named(&*check, written)
        }
        false => match luminus_checker_state::resolve::path(&mut *check, head, &fields)? {
            Some((luminus_names::names::Stands::Member(block, member), taken))
                if taken == fields.len() =>
            {
                Some((block, *member))
            }
            _ => None,
        },
    };
    Ok(callee
        .filter(|(block, member)| is_frame_array(&mut *check, block, *member))
        .map(|(block, member)| (block, member, entries)))
}

/// The walk of a call of `alloca` by the rule of a call, which reads its
/// entries against its binders.
pub(crate) fn frame_array_call<'s>(
    block: &'s std::sync::Arc<luminus_rules::terms::Block>,
    member: luminus_rules::terms::Member,
    entries: luminus_abstract_syntax::Children<'s>,
    node: Node,
    subject: Option<luminus_rules::Subject>,
) -> impl FnMut(&mut Walking<'s>) -> Stopping<luminus_rules::Typed> {
    let mut subject = subject;
    move |check: &mut Walking<'s>| {
        let callee = luminus_checker_state::resolve::member(&mut check.checker, block, member)?;
        let subject = match subject.take() {
            Some(subject) => subject,
            None => check.checker.rules.counting().subject(),
        };
        crate::calls::call::call(check, node, callee, subject, (entries, None))
    }
}

/// Where a cell is made, and how long it lives.
#[derive(Clone, Copy)]
enum Made {
    /// A statement of the block in work: the scope is the rest of the
    /// block.
    Statement,
    /// In front of the statement in work: the scope is that statement
    /// alone where `of_statement`, else the rest of the block.
    InFront { of_statement: bool },
}

/// A cell made by the call `walk` gives, opened into its address, named
/// `name`, its whole access, empty, and its frame mark, and kept beside
/// its address with the type it holds: `held`, or where none is given
/// the type its address points to. The address and the mark.
fn made_by<'s>(
    check: &mut Walking<'s>,
    node: Node,
    name: Option<&'s str>,
    walk: &mut dyn FnMut(&mut Walking<'s>) -> Stopping<luminus_rules::Typed>,
    held: Option<Value>,
    place: Made,
) -> Stopping<(Local, Local)> {
    let made = match place {
        Made::InFront { .. } => {
            let began = check.checker.rules.counting().began();
            let call = walk(check)?;
            in_front(check, node, began, call, 3)?
        }
        Made::Statement => {
            let whole = crate::blocks::binding::bind_walked_value(check, node, walk)?;
            crate::blocks::binding::opened_statement(check, whole, &[name, None, None])?
        }
    };
    let [at, _access, mark] = made[..] else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let held = match held {
        Some(held) => held,
        None => {
            let address = check.checker.rules.local_type(at);
            check
                .typing()
                .pointed(address)?
                .ok_or(luminus_rules::Wrong::malformed())?
        }
    };
    check.cells.cells.insert(
        at,
        Cell {
            mark,
            held,
            of_statement: matches!(place, Made::InFront { of_statement: true }),
        },
    );
    Ok((at, mark))
}

/// A cell made and written with `initial`, its address named `name`: as
/// statements of the block in work after the binding of a binder, and
/// in front of the statement in work for a value in no place. With no
/// `initial` it is left empty.
fn made<'s>(
    check: &mut Walking<'s>,
    node: Node,
    name: Option<&'s str>,
    (initial, held): (Option<Value>, Value),
    of_statement: bool,
) -> Stopping<Local> {
    // A `type` applied is held at the some-type that leaves out its
    // positional value parameters, its value packed.
    let (held, packed) = match crate::construction::some::of_cell(check, held)? {
        Some((some, _)) => (some, true),
        None => (held, false),
    };
    let cell = role(check.checker(), node, Role::FrameCell)?;
    let write = role(check.checker(), node, Role::Write)?;
    let mut cell_call = move |check: &mut Walking<'s>| {
        let typed = luminus_rules::Typing::part_apart(check, |check| {
            Ok::<_, Stop>(check.checker.rules.writing().written_typed(held)?)
        })?;
        let cell = luminus_checker_unification::library::mentioned(check.asking().checker, cell)?;
        call_written(
            check,
            node,
            cell,
            vec![(Some("T"), Operand::Walked { node, part: typed })],
        )
    };
    let write_call = move |check: &mut Walking<'s>, at: Local, initial: Value| {
        let write = luminus_checker_unification::library::mentioned(check.asking().checker, write)?;
        let address = luminus_rules::Typing::part_apart(check, |check| {
            Ok::<_, Stop>(check.typing().variable(Fresh::NEW, at)?)
        })?;
        // The value is an operand of `write`, so what it uses is counted
        // there: a value used once is used by the write.
        let given = luminus_rules::Typing::part_apart(check, |check| {
            let given = check
                .checker
                .rules
                .writing()
                .written_operand(initial, None)?;
            if packed {
                let expected = check.typing().as_type(held)?;
                return crate::construction::some::packed(
                    &mut check.tokens(),
                    node,
                    given,
                    expected,
                );
            }
            Ok::<_, Stop>(given)
        })?;
        call_written(
            check,
            node,
            write,
            vec![
                (
                    Some("at"),
                    Operand::Walked {
                        node,
                        part: address,
                    },
                ),
                (Some("value"), Operand::Walked { node, part: given }),
            ],
        )
    };
    let place = match of_statement {
        true => Made::InFront { of_statement: true },
        false => Made::Statement,
    };
    let (at, _) = made_by(check, node, name, &mut cell_call, Some(held), place)?;
    match (initial, of_statement) {
        (None, _) => {}
        (Some(initial), true) => {
            let began = check.checker.rules.counting().began();
            let call = write_call(check, at, initial)?;
            in_front(check, node, began, call, 1)?;
        }
        (Some(initial), false) => {
            written_statement(check, node, move |check| write_call(check, at, initial))?;
        }
    }
    Ok(at)
}

/// A call bound in front of the statement in work and opened there into
/// `count` names with none written.
fn in_front(
    check: &mut Walking<'_>,
    node: Node,
    began: luminus_rules::Began,
    call: luminus_rules::Typed,
    count: usize,
) -> Stopping<Vec<Local>> {
    match luminus_checker_tokens::in_front::opened(&mut check.tokens(), node, began, call, count)? {
        Some(names) => Ok(names),
        None => Err(crate::front::bound_in_front::no_statement_takes(
            check.checker(),
            node,
            "an index of a value in no place where no statement stands in front",
            "memory.md#a-local-with-an-address",
        )),
    }
}

/// The cell a local is the address of; none for any other.
pub(crate) fn cell_of(cells: &crate::places::cells::Cells, local: Local) -> Option<Cell> {
    cells.cells.get(&local).copied()
}

/// A read by name of a local with an address: where code runs, `read` or
/// `move_out` at its address by the class of what it holds, bound in
/// front; where nothing runs, the value the access at its address holds.
// tidy(decides read_of_cell_not_full): a cell written `.Uninitialized`, read
pub(crate) fn read(
    check: &mut Walking<'_>,
    node: Node,
    at: Local,
    cell: Cell,
) -> Stopping<luminus_rules::Typed> {
    if check.checker.rules.count_kept().position_here().erased() {
        let Some(held) = luminus_checker_tokens::search::address::held_at(
            &mut check.tokens(),
            node,
            Value::local(at),
        )?
        else {
            return Err(check.checker.error_found_by(
                Code::NoAccessHere,
                "memory.md",
                at_node(node),
                Message::new("no access to the cell of this local is in scope"),
            ));
        };
        let Some(value) = luminus_checker_unification::heads::full_value(
            &mut check.asking(),
            node,
            cell.held,
            held,
        )?
        else {
            return Err(check.checker.error_found_by(
                Code::ReadOfCellNotFull,
                "memory.md",
                at_node(node),
                Message::new("the cell of this local holds no value here: write it first"),
            ));
        };
        // A cell of a some-type holds the value packed.
        let value = match luminus_checker_tokens::moves::mend::pieces::fields(
            check.checker(),
            cell.held,
        )? {
            Some(count) => check.typing().field_of(value, count as u32 - 1)?,
            None => value,
        };
        return Ok(check.checker.rules.writing().written_typed(value)?);
    }
    let address = check.typing().variable(Fresh::NEW, at)?;
    crate::places::place::read_cell(check, node, address)
}

/// `mutable x = e;` of a local with an address: the write of the value.
pub(crate) fn written<'s>(
    check: &mut Walking<'s>,
    item: Node,
    at: Local,
    value: Node,
) -> Stopping<()> {
    let address = check.typing().variable(Fresh::NEW, at)?;
    let subject = check.checker.rules.counting().subject();
    crate::places::place::write(
        check,
        item,
        crate::places::place::Place {
            root: crate::places::place::Root::Value(address),
            steps: vec![(crate::places::place::Step::Dereference, subject)],
        },
        value,
    )
}

/// The end of the cell whose address is `at`: `end_cell` at its address
/// with its mark, a statement of the block in work, its token found by
/// the search. Where and when a cell ends is the end of a path's
/// (`path_end.rs`, `close`).
pub(crate) fn end<'s>(check: &mut Walking<'s>, node: Node, at: Local, cell: Cell) -> Stopping<()> {
    let end = role(check.checker(), node, Role::EndCell)?;
    let mut walk = move |check: &mut Walking<'s>| {
        let end = luminus_checker_unification::library::mentioned(check.asking().checker, end)?;
        let address = luminus_rules::Typing::part_apart(check, |check| {
            Ok::<_, Stop>(check.typing().variable(Fresh::NEW, at)?)
        })?;
        let mark = luminus_rules::Typing::part_apart(check, |check| {
            Ok::<_, Stop>(check.typing().variable(Fresh::NEW, cell.mark)?)
        })?;
        call_written(
            check,
            node,
            end,
            vec![
                (
                    Some("at"),
                    Operand::Walked {
                        node,
                        part: address,
                    },
                ),
                (Some("mark"), Operand::Walked { node, part: mark }),
            ],
        )
    };
    crate::statement_end::ends::ended(check, |check| {
        crate::blocks::binding::bind_walked(check, node, &mut walk)
    })?;
    Ok(())
}

/// The cell at `at` is ended on every path from here: it is no cell
/// after.
pub(crate) fn ended(check: &mut Walking<'_>, at: Local) {
    check.cells.cells.remove(&at);
}

/// A write of a cell as a statement, `walk` its call, and the statement
/// that opens what it gives back: the access is a local of its own, which
/// a loop carries as it is.
pub(super) fn written_statement<'s>(
    check: &mut Walking<'s>,
    node: Node,
    mut walk: impl FnMut(&mut Walking<'s>) -> Stopping<luminus_rules::Typed>,
) -> Stopping<()> {
    let whole = crate::blocks::binding::bind_walked_value(check, node, &mut walk)?;
    crate::blocks::binding::opened_statement(check, whole, &[None])?;
    Ok(())
}

/// The member that plays a role a local with an address reads; LUS1004,
/// naming the form, where the run has none.
pub(super) fn role<'s>(
    check: &mut luminus_checker_state::checker::Checker<'s>,
    node: Node,
    name: Role,
) -> Stopping<Played<'s>> {
    check.needed(name, at_node(node), "a local with an address")
}

/// The member that plays a role a local with an address reads, mentioned
/// (`role`).
pub(crate) fn walked(
    check: &mut Walking<'_>,
    node: Node,
    name: Role,
) -> Stopping<luminus_rules::Typed> {
    let played = role(check.checker(), node, name)?;
    luminus_checker_unification::library::mentioned(check.asking().checker, played)
}

/// The address of the field `name` of the record in the cell at `at`
/// (`language/memory.md`, A record in a cell): of type `Pointer` of the
/// cell of the field, written by the rule (`Check::field_address`).
/// The field is read off the record of the frame of the cell, so a path
/// goes through a some-type to its value.
pub(super) fn field_address(
    check: &mut Walking<'_>,
    node: Node,
    at: luminus_rules::Typed,
    name: Name,
) -> Stopping<luminus_rules::Typed> {
    match field(check, node, at, name)? {
        Field::Cell(address) => Ok(address),
        Field::Content(..) => Err(check.checker.error(
            Code::NotAPlace,
            luminus_checker_state::checker::name(name),
            Message::new("an erased or `tracked` field has no cell, and so no address"),
        )),
    }
}

/// What a field of the record in a cell is: a cell, at its address, or,
/// erased or `tracked`, a field of the content only, by its number, with
/// the address of the record given back (`language/memory.md`, A record
/// in a cell).
pub(super) enum Field {
    Cell(luminus_rules::Typed),
    Content(u32, luminus_rules::Typed),
}

/// The field `name` of the record in the cell at `at`: the address of its
/// cell (`field_address`), or its number where it has none.
pub(super) fn field(
    check: &mut Walking<'_>,
    node: Node,
    at: luminus_rules::Typed,
    name: Name,
) -> Stopping<Field> {
    field_of(check, node, at, name, None)
}

/// The field `name` of the record in the cell at `at`, of the constructor
/// `known` where the caller knows it, else of the one a token at the cell
/// states.
pub(super) fn field_of(
    check: &mut Walking<'_>,
    node: Node,
    at: luminus_rules::Typed,
    name: Name,
    known: Option<luminus_rules::terms::ConstructorNumber>,
) -> Stopping<Field> {
    let written = check.checker.here.statement().text(name);
    let Some(of) = check.typing().pointed(at.type_())? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let no_such_field = |check: &mut Walking<'_>| {
        check.checker.error_found_by(
            Code::NoSuchField,
            "memory.md",
            luminus_checker_state::checker::name(name),
            Message::new("the cell has no field `{name}`")
                .with("name", luminus_diagnostics::Value::Text(written.to_owned())),
        )
    };
    // A record, or the record of the constructor the token at the
    // address states: in the branch `.C` of a `match` on the address, or
    // after a write of `.C(...)` (`language/memory.md`, A variant in a
    // cell).
    let (found, stated) = match check.typing().cell_record(of)? {
        Some(record) => (
            luminus_checker_report::printer::constructor_field_signs(
                &mut check.checker,
                record,
                None,
            )?,
            true,
        ),
        None => {
            let address = check.typing().value(&at)?;
            let stated = match known {
                Some(known) => Some(known),
                None => luminus_checker_tokens::search::address::stated_constructor(
                    &mut check.tokens(),
                    node,
                    of,
                    address,
                )?,
            };
            match stated {
                Some(constructor) => (
                    luminus_checker_report::printer::constructor_field_signs_at(
                        &mut check.checker,
                        of,
                        constructor,
                    )?,
                    true,
                ),
                None => (None, false),
            }
        }
    };
    let Some((fields, signs)) = found else {
        return Err(match !stated && check.typing().has_constructors(of)? {
            true => check.checker.error_found_by(
                Code::NoSuchField,
                "memory.md",
                luminus_checker_state::checker::name(name),
                Message::new(
                    "no token at the cell states which constructor it holds: a field \
                     `{name}` is read in the branch of a `match` on the address",
                )
                .with("name", luminus_diagnostics::Value::Text(written.to_owned())),
            ),
            false => no_such_field(check),
        });
    };
    let Some(position) = signs
        .iter()
        .position(|field| field.name.as_deref() == Some(written))
    else {
        return Err(no_such_field(check));
    };
    let field = luminus_rules::FieldAt::new(fields.constructor, position as u32);
    let cell = match check.typing().field_cell(of, field)? {
        luminus_rules::FieldCell::None => return Ok(Field::Content(position as u32, at)),
        cell @ (luminus_rules::FieldCell::Type(_) | luminus_rules::FieldCell::Mentions) => {
            cell_type(&mut check.tokens(), of, field, cell)?
        }
    };
    let _ = node;
    // The cell's address type is read as the known `Address`.
    let pointer = check.checker.members.proved(Role::Pointer, Role::Pointer)?;
    let pointer =
        luminus_checker_unification::library::applied(&mut check.asking(), pointer, &[cell])?;
    let step = check.typing().field_address(Fresh::NEW, at, field)?;
    let address = luminus_checker_unification::parts::driven(check, step, |check, _, _| {
        Ok(check.checker.rules.writing().written_typed(pointer)?)
    })?;
    Ok(Field::Cell(address))
}

/// A field with no cell of the record in the cell at `address`, read: a
/// projection of the content the access there holds, never a load. An
/// erased field is read off the content, where code runs and where
/// nothing does; a `tracked` one is the token the cut of the access takes
/// out of it (`tokens::token_of_field`), and where nothing runs it is read
/// off the content too.
// tidy(decides read_of_cell_not_full): a cell written `.Uninitialized`, a field read
pub(super) fn content_field(
    check: &mut Walking<'_>,
    node: Node,
    address: luminus_rules::Typed,
    position: u32,
) -> Stopping<luminus_rules::Typed> {
    let Some(of) = check.typing().pointed(address.type_())? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let address = check.typing().value(&address)?;
    let no_access = |check: &mut Walking<'_>| {
        check.checker.error_found_by(
            Code::NoAccessHere,
            "memory.md",
            at_node(node),
            Message::new("no access to this cell is in scope"),
        )
    };
    let Some(content) =
        luminus_checker_tokens::search::address::held_at(&mut check.tokens(), node, address)?
    else {
        return Err(no_access(check));
    };
    let Some(record) = check.typing().cell_record(of)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let Some(value) =
        luminus_checker_unification::heads::full_value(&mut check.asking(), node, of, content)?
    else {
        return Err(check.checker.error_found_by(
            Code::ReadOfCellNotFull,
            "memory.md",
            at_node(node),
            Message::new("the cell holds no value here: write it first"),
        ));
    };
    let (mark, type_) = check
        .checker
        .rules
        .counting()
        .field_type(record, value, position)?;
    let class = check.checker.rules.converting().class_of(type_)?;
    // Where nothing runs a `tracked` field is read off the content too:
    // nothing is moved there.
    let erased = check.checker.rules.count_kept().position_here().erased();
    let token = !erased
        && mark != Some(luminus_rules::terms::Class::Ghost)
        && class.used_once == luminus_rules::Answer::Yes;
    if !token {
        let field = check.typing().field_of(value, position)?;
        return Ok(check.checker.rules.writing().written_typed(field)?);
    }
    match luminus_checker_tokens::search::address::token_of_field(
        &mut check.tokens(),
        node,
        address,
        position,
    )? {
        Some(held) => luminus_checker_tokens::moves::written(&mut check.tokens(), &held),
        None => Err(no_access(check)),
    }
}

/// A read of the cell at the address `at`, walked: `read` or `move_out`
/// by the class of what the cell holds, bound in front from `began` and
/// opened, its equation taken apart so that the value read is the
/// content.
pub(super) fn read_at(
    check: &mut Walking<'_>,
    node: Node,
    began: luminus_rules::Began,
    at: Operand,
) -> Stopping<Typed> {
    let Operand::Walked { part, .. } = &at else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let pointer = match luminus_checker_unification::shapes::called(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::WhereTheStepStands,
        part.type_(),
    )? {
        Some((of, Some(arguments)))
            if arguments.count() == 1
                && luminus_checker_state::roles::plays(
                    &mut check.checker,
                    of.block,
                    of.member,
                    Role::Pointer,
                ) =>
        {
            Some(check.checker.rules.converting().argument_at(arguments, 0))
        }
        _ => None,
    };
    let Some(held) = pointer else {
        return Err(check.checker.error_found_by(
            Code::NoSuchField,
            "memory.md",
            at_node(node),
            Message::new(
                "`.dereference` names the cell an address points to, and this is no `Pointer`",
            ),
        ));
    };
    let free = matches!(check.checker.rules.converting().class_of(held?)?, class if class.in_program == luminus_rules::Answer::Yes && class.used_once == luminus_rules::Answer::No);
    let name = if free { Role::Read } else { Role::MoveOut };
    let read = check
        .checker
        .needed(name, at_node(node), "a read of a cell")?;
    let function = luminus_checker_unification::library::mentioned(check.asking().checker, read)?;
    let depth = check.checker.scope.entries().len();
    let made = luminus_checker_state::checker::unknowns(&mut check.checker).made();
    let read = call_written(check, node, function, vec![(Some("at"), at)])?;
    crate::places::place::known_read(check, node, (began, depth, made), read)
}

/// A `T` where a `Content(T)` is expected is its `.Initialized`
/// (`language/memory.md`, A cell and its content): a value of `T`, and a
/// constructor of `T`, a literal or a call whose type only that place
/// fixes, each taken at `T`. None where no `Content` is expected, where
/// the part names a constructor of `Content`, and where it is a value of
/// the `Content` expected.
pub(crate) fn initialized(
    check: &mut Walking<'_>,
    node: Node,
    expected: Expected,
) -> Stopping<Option<Typed>> {
    let Some(call) = luminus_checker_unification::library::former_call(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::AsItStands,
        expected.type_(),
        &[Role::Content],
    )?
    else {
        return Ok(None);
    };
    if call.len() != 1 {
        return Ok(None);
    }
    let statement = check.checker.here.statement();
    // A name and a call have a type of their own: a value of the
    // `Content` expected stands as it is. Any other form, as a `match`
    // or a block, is checked against the `Content`, and what gives its
    // value meets it there.
    let takes_its_type = match statement.type_source(node) {
        // `.Uninitialized` and `.Initialized(v)` are of `Content`.
        TypeSource::Constructor {
            name: Some(name), ..
        } if luminus_rules::enumerations::ContentForm::NAMES.contains(&statement.text(name)) => {
            return Ok(None);
        }
        TypeSource::Constructor { .. }
        | TypeSource::Literal { .. }
        | TypeSource::Tuple
        | TypeSource::List
        | TypeSource::Array => true,
        TypeSource::Named => false,
        TypeSource::Own
        | TypeSource::Lambda
        | TypeSource::Hole
        | TypeSource::EndsIn
        | TypeSource::Arithmetic(_) => return Ok(None),
    };
    let initialized = luminus_rules::enumerations::ContentForm::Initialized.number();
    if takes_its_type {
        return construct_numbered(check, node, expected, initialized, move |check, asked| {
            check_against(check, node, asked)
        })
        .map(Some);
    }
    let part = luminus_rules::Typing::part_apart(check, |check| infer(check, node))?;
    if let Some((of, _)) = luminus_checker_unification::shapes::called(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::AsItStands,
        part.type_(),
    )? && luminus_checker_state::roles::plays(
        &mut check.checker,
        of.block,
        of.member,
        Role::Content,
    ) {
        return checked(&mut check.tokens(), node, part, expected).map(Some);
    }
    // A value of the full type is packed where the content is of some
    // value of it.
    construct_numbered(check, node, expected, initialized, move |check, asked| {
        if crate::construction::some::packs(&mut check.asking(), part.type_(), asked.type_())? {
            return crate::construction::some::packed(&mut check.tokens(), node, part, asked);
        }
        checked(&mut check.tokens(), node, part, asked)
    })
    .map(Some)
}
