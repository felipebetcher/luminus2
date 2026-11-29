//! A local with an address (`language/memory.md`, A local with an
//! address): a binder that has a cell in the frame (`places.rs`,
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
//! read the one as the other (`luminus_conversion`, `addresses.rs`, a
//! cell of the frame is read off its mark). The member that plays
//! `alloca` is found by its role, never by its name.
//!
//! Where it is bound the checker writes the value, with no name, then
//! `cell(T)` of `memory.lus`, opened into the address, the whole access,
//! empty, and the frame mark, each with no name, then the write of the
//! value into the cell. The name of the local stands for the address, and
//! the checker keeps the cell beside it (`Logs::cells`): a read by name
//! is a read of the cell (`places.rs`, `read_cell`) where code runs, and
//! the value the access in scope at the address holds where nothing runs;
//! `mutable x = e;` is `write`; `x.pointer` is the address. Each access
//! is found by the search (`luminus_checker_tokens`), which forgets a content of class
//! `free` where an empty cell is asked. At the end of the block, before
//! its value is given, each cell it bound ends, the last first, by
//! `end_cell` with its mark, which only `end_cell` takes (`Check::take`); a cell
//! of a statement ends after its statement.
//!
//! Every way a path leaves a block that bound a cell ends the cell on that
//! path, after the value of the path is named (`paths.rs`). A write opens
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
//! Time: O(1) calls for each binding, read, write and end beside their
//! walks.

use luminus_diagnostics::{Code, Message};
use luminus_rules::{Fresh, Local, Value};
use luminus_syntax::{Node, Token};

use crate::expression::call_written;
use crate::layer::Walking;
use luminus_checker_asking::operands::Operand;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_tokens::pieces::cell_type;
use luminus_names::role_table::Role;

/// The cell of a local with an address, kept beside its address.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Cell {
    /// The frame mark of the cell, which its end takes.
    pub(crate) mark: Local,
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
    name: Token,
    initial: Local,
) -> Stopping<()> {
    let written = check.state.statement().token_text(name);
    let held = check.local_type(initial);
    made(
        check,
        item,
        Some(written),
        (Some(Value::Local(initial)), held),
        false,
    )
    .map(|_| ())
}

/// Binds the local `name` to a cell in the frame of type `held`, made and
/// left empty: the binding of a start (`starts.rs`, `binding`). The
/// address.
pub(crate) fn bind_empty<'s>(
    check: &mut Walking<'s>,
    item: Node,
    name: Token,
    held: Value,
) -> Stopping<Local> {
    let written = check.state.statement().token_text(name);
    made(check, item, Some(written), (None, held), false)
}

/// A value in no place that an index is taken of, in a cell of its own
/// for its statement (`language/memory.md`, Paths): the address.
pub(crate) fn bind_for_statement(
    check: &mut Walking<'_>,
    node: Node,
    value: luminus_rules::Typed,
) -> Stopping<luminus_rules::Typed> {
    let held = value.type_();
    let value = check.value(&value)?;
    let at = made(check, node, None, (Some(value), held), true)?;
    Ok(check.variable(Fresh::NEW, at)?)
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
pub(crate) fn is_frame_array(
    check: &mut Walking<'_>,
    block: &std::sync::Arc<luminus_rules::terms::Block>,
    member: luminus_rules::terms::Member,
) -> bool {
    !matches!(check.standing(), luminus_rules::Standing::Erased)
        && luminus_checker_state::roles::plays(check, block, member, Role::Alloca)
}

/// The member that plays `alloca` and the entries of its call, where a
/// value is that call alone, by a name or a path, where code runs.
pub(crate) fn called_frame_array<'s>(
    check: &mut Walking<'s>,
    value: Node,
) -> Stopping<
    Option<(
        &'s std::sync::Arc<luminus_rules::terms::Block>,
        luminus_rules::terms::Member,
        luminus_syntax::Children<'s>,
    )>,
> {
    let statement = check.state.statement();
    let luminus_syntax::Expression::Operand { primary, postfixes } = statement.expression(value)
    else {
        return Ok(None);
    };
    let luminus_syntax::Expression::Name(head) = statement.expression(primary) else {
        return Ok(None);
    };
    let postfixes: Vec<luminus_syntax::Postfix<'s>> =
        postfixes.map(|node| statement.postfix(node)).collect();
    let Some((luminus_syntax::Postfix::Call(entries), fields)) = postfixes.split_last() else {
        return Ok(None);
    };
    let Some(fields) = fields
        .iter()
        .map(|postfix| match postfix {
            luminus_syntax::Postfix::Field(name) => Some(*name),
            _ => None,
        })
        .collect::<Option<Vec<Token>>>()
    else {
        return Ok(None);
    };
    let callee = match fields.is_empty() {
        true => {
            let written = statement.token_text(head);
            luminus_checker_state::resolve::member_named(&mut check.below.state, written)
        }
        false => match luminus_checker_state::resolve::path(check, head, &fields)? {
            Some((luminus_names::names::Stands::Member(block, member), taken))
                if taken == fields.len() =>
            {
                Some((block, *member))
            }
            _ => None,
        },
    };
    Ok(callee
        .filter(|(block, member)| is_frame_array(check, block, *member))
        .map(|(block, member)| (block, member, *entries)))
}

/// The walk of a call of `alloca` by the rule of a call, which reads its
/// entries against its binders.
pub(crate) fn frame_array_call<'s>(
    block: &'s std::sync::Arc<luminus_rules::terms::Block>,
    member: luminus_rules::terms::Member,
    entries: luminus_syntax::Children<'s>,
    node: Node,
    subject: Option<luminus_rules::Subject>,
) -> impl FnMut(&mut Walking<'s>) -> Stopping<luminus_rules::Typed> {
    let mut subject = subject;
    move |check: &mut Walking<'s>| {
        let callee = luminus_checker_state::resolve::member(check, block, member)?;
        let subject = match subject.take() {
            Some(subject) => subject,
            None => check.subject(),
        };
        crate::expression::call(check, node, callee, subject, entries)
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
            let began = check.began();
            let call = walk(check)?;
            in_front(check, node, began, call, 3)?
        }
        Made::Statement => {
            let whole = crate::statements::bind_walked_value(check, node, walk)?;
            let Value::Local(whole) = whole else {
                return Err(luminus_rules::Wrong::Malformed.into());
            };
            crate::statements::opened_statement(check, whole, &[name, None, None])?
        }
    };
    let [at, _access, mark] = made[..] else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    let held = match held {
        Some(held) => held,
        None => {
            let address = check.local_type(at);
            check
                .pointed(address)?
                .ok_or(luminus_rules::Wrong::Malformed)?
        }
    };
    check.logs.cells.insert(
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
    let (held, packed) = match crate::some::of_cell(check, held)? {
        Some((some, _)) => (some, true),
        None => (held, false),
    };
    let cell = role(check, node, Role::FrameCell)?;
    let write = role(check, node, Role::Write)?;
    let mut cell_call = move |check: &mut Walking<'s>| {
        let typed = luminus_rules::Typing::part_apart(check, |check| {
            Ok::<_, Stop>(check.written_typed(held)?)
        })?;
        let cell = cell.clone_walked(check)?;
        call_written(
            check,
            node,
            cell,
            vec![(Some("T"), Operand::Walked { node, part: typed })],
        )
    };
    let write_call = move |check: &mut Walking<'s>, at: Local, initial: Value| {
        let write = write.clone_walked(check)?;
        let address = luminus_rules::Typing::part_apart(check, |check| {
            Ok::<_, Stop>(check.variable(Fresh::NEW, at)?)
        })?;
        let given = luminus_rules::Typing::part_apart(check, |check| {
            let given = check.written_typed(initial)?;
            if packed {
                let expected = check.as_type(held)?;
                return crate::some::packed(check, node, given, expected);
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
            let began = check.began();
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
    match luminus_checker_tokens::in_front::opened(check, node, began, call, count)? {
        Some(names) => Ok(names),
        None => Err(check.state.error_found_by(
            Code::OperatorCannotBeUsed,
            "values.md#operators",
            at_node(node),
            Message::new(
                "an index of a value in no place binds it to a cell, and no statement stands here to bind it in front: write it in the body of a function",
            ),
        )),
    }
}

/// Whether a cell was bound since the scope stood at `depth`.
pub(crate) fn bound_since(check: &Walking<'_>, depth: usize) -> bool {
    crate::root_module::leaves_main(check, depth)
        || check.state.scope()[depth.min(check.state.scope().len())..]
            .iter()
            .any(|entry| matches!(entry.local, Value::Local(local) if cell_of(check, local).is_some()))
}

/// Whether a cell ends where a path leaves to `depth` with `value`: one
/// was bound since, or the value indexes, and may index a value in no
/// place, whose cell ends before the value is given.
pub(crate) fn ending(check: &Walking<'_>, depth: usize, value: Option<Node>) -> bool {
    bound_since(check, depth) || value.is_some_and(|value| crate::places::indexes(check, value))
}

/// The cell a local is the address of; none for any other.
pub(crate) fn cell_of(check: &Walking<'_>, local: Local) -> Option<Cell> {
    check.logs.cells.get(&local).copied()
}

/// A read by name of a local with an address: where code runs, `read` or
/// `move_out` at its address by the class of what it holds, bound in
/// front; where nothing runs, the value the access at its address holds.
pub(crate) fn read(
    check: &mut Walking<'_>,
    node: Node,
    at: Local,
    cell: Cell,
) -> Stopping<luminus_rules::Typed> {
    if matches!(check.standing(), luminus_rules::Standing::Erased) {
        let Some(held) = luminus_checker_tokens::address::held_at(check, node, Value::Local(at))?
        else {
            return Err(check.state.error_found_by(
                Code::NoAccessHere,
                "memory.md",
                at_node(node),
                Message::new("no access to the cell of this local is in scope"),
            ));
        };
        let Some(Some(value)) = luminus_checker_asking::heads::content_value(
            check,
            luminus_checker_asking::shapes::Stands::WhereTheStepStands,
            held,
        )?
        else {
            return Err(check.state.error_found_by(
                Code::ReadOfCellNotFull,
                "memory.md",
                at_node(node),
                Message::new("the cell of this local holds no value here: write it first"),
            ));
        };
        // A cell of a some-type holds the value packed.
        let value = match luminus_checker_tokens::pieces::fields(check, cell.held)? {
            Some(count) => check.field_of(value, count as u32 - 1)?,
            None => value,
        };
        return Ok(check.written_typed(value)?);
    }
    let address = check.variable(Fresh::NEW, at)?;
    crate::places::read_cell(check, node, address)
}

/// `mutable x = e;` of a local with an address: the write of the value.
pub(crate) fn written<'s>(
    check: &mut Walking<'s>,
    item: Node,
    at: Local,
    value: Node,
) -> Stopping<()> {
    let address = check.variable(Fresh::NEW, at)?;
    let subject = check.subject();
    crate::places::write(
        check,
        item,
        crate::places::Place {
            root: crate::places::Root::Value(address),
            steps: vec![(crate::places::Step::Dereference, subject)],
        },
        value,
    )
}

/// The ends of the cells bound since the scope stood at `depth`, the
/// last first, each a statement of the block in work; they are no cells
/// after it.
pub(crate) fn ended<'s>(check: &mut Walking<'s>, node: Node, depth: usize) -> Stopping<()> {
    let ending = ended_at(check, node, depth, false)?;
    for at in ending {
        check.logs.cells.remove(&at);
    }
    Ok(())
}

/// The ends of the cells of values in no place bound since the scope
/// stood at `depth`, where their statement ends; they are no cells after
/// it.
pub(crate) fn ended_with_statement<'s>(
    check: &mut Walking<'s>,
    node: Node,
    depth: usize,
) -> Stopping<()> {
    for at in ended_at(check, node, depth, true)? {
        check.logs.cells.remove(&at);
    }
    Ok(())
}

/// The ends of the cells bound since the scope stood at `depth`, the last
/// first, written where a path leaves their scope by a jump or an end of
/// a part: they stay cells on the other paths. A cell of a statement
/// bound while a block with no statement of its own is walked
/// (`Writing::lent`) is that block's, on its one path: where the block
/// ends, it is no cell after, and its statement does not end it again.
/// The answer is the addresses ended. O(the binders since `depth`).
pub(crate) fn ended_at<'s>(
    check: &mut Walking<'s>,
    node: Node,
    depth: usize,
    of_statement: bool,
) -> Stopping<Vec<Local>> {
    let lent = match check
        .token_frames()
        .last::<luminus_checker_tokens::in_front::Front>()
    {
        Some(luminus_checker_tokens::in_front::Front::Writing(writing)) => writing.lent,
        Some(luminus_checker_tokens::in_front::Front::Body(_, _, _, lent)) => *lent,
        _ => false,
    };
    let ending: Vec<(Local, Cell)> = check.state.scope()[depth..]
        .iter()
        .rev()
        .filter_map(|entry| match entry.local {
            Value::Local(local) => cell_of(check, local).map(|cell| (local, cell)),
            _ => None,
        })
        .filter(|(_, cell)| cell.of_statement || !of_statement)
        .collect();
    let mut ended = Vec::with_capacity(ending.len());
    for (at, cell) in ending {
        let end = role(check, node, Role::EndCell)?;
        let mut walk = move |check: &mut Walking<'s>| {
            let end = end.clone_walked(check)?;
            let address = luminus_rules::Typing::part_apart(check, |check| {
                Ok::<_, Stop>(check.variable(Fresh::NEW, at)?)
            })?;
            let mark = luminus_rules::Typing::part_apart(check, |check| {
                Ok::<_, Stop>(check.variable(Fresh::NEW, cell.mark)?)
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
        let since = luminus_checker_asking::unify::Since::begin(check);
        crate::statements::bind_walked(check, node, &mut walk)?;
        crate::ends::settle_statement(check, since)?;
        if lent && cell.of_statement && !of_statement {
            check.logs.cells.remove(&at);
        }
        ended.push(at);
    }
    // A path that leaves the body of `main` leaves, after its cells,
    // what `main` may leave.
    if !of_statement && crate::root_module::leaves_main(check, depth) {
        crate::root_module::left(check, node)?;
    }
    Ok(ended)
}

/// A write of a cell as a statement, `walk` its call, and the statement
/// that opens what it gives back: the access is a local of its own, which
/// a loop carries as it is.
pub(crate) fn written_statement<'s>(
    check: &mut Walking<'s>,
    node: Node,
    mut walk: impl FnMut(&mut Walking<'s>) -> Stopping<luminus_rules::Typed>,
) -> Stopping<()> {
    let whole = crate::statements::bind_walked_value(check, node, &mut walk)?;
    let Value::Local(whole) = whole else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    crate::statements::opened_statement(check, whole, &[None])?;
    Ok(())
}

/// A member of the library found once and walked at each call.
#[derive(Clone, Copy)]
pub(crate) struct Library<'s> {
    block: &'s std::sync::Arc<luminus_rules::terms::Block>,
    member: luminus_rules::terms::Member,
}

impl<'s> Library<'s> {
    pub(crate) fn clone_walked(self, check: &mut Walking<'s>) -> Stopping<luminus_rules::Typed> {
        luminus_checker_state::resolve::member(check, self.block, self.member)
    }
}

/// The member that plays a role a local with an address reads; LUS1004,
/// naming the form, where the run has none.
pub(crate) fn role<'s>(check: &mut Walking<'s>, node: Node, name: Role) -> Stopping<Library<'s>> {
    match check.state.role(name) {
        Some((block, member)) => Ok(Library { block, member }),
        None => Err(luminus_checker_asking::library::missing(
            check,
            node,
            name,
            "a local with an address",
        )),
    }
}

/// The address of the field `name` of the record in the cell at `at`
/// (`language/memory.md`, A record in a cell): of type `Pointer` of the
/// cell of the field, written by the rule (`Check::field_address`).
/// The field is read off the record of the frame of the cell, so a path
/// goes through a some-type to its value.
pub(crate) fn field_address(
    check: &mut Walking<'_>,
    node: Node,
    at: luminus_rules::Typed,
    name: Token,
) -> Stopping<luminus_rules::Typed> {
    match field(check, node, at, name)? {
        Field::Cell(address) => Ok(address),
        Field::Content(..) => Err(check.state.error(
            Code::NotAPlace,
            luminus_checker_state::checker::token(name),
            Message::new("an erased or `tracked` field has no cell, and so no address"),
        )),
    }
}

/// What a field of the record in a cell is: a cell, at its address, or,
/// erased or `tracked`, a field of the content only, by its number, with
/// the address of the record given back (`language/memory.md`, A record
/// in a cell).
pub(crate) enum Field {
    Cell(luminus_rules::Typed),
    Content(u32, luminus_rules::Typed),
}

/// The field `name` of the record in the cell at `at`: the address of its
/// cell (`field_address`), or its number where it has none.
pub(crate) fn field(
    check: &mut Walking<'_>,
    node: Node,
    at: luminus_rules::Typed,
    name: Token,
) -> Stopping<Field> {
    field_of(check, node, at, name, None)
}

/// The field `name` of the record in the cell at `at`, of the constructor
/// `known` where the caller knows it, else of the one a token at the cell
/// states.
pub(crate) fn field_of(
    check: &mut Walking<'_>,
    node: Node,
    at: luminus_rules::Typed,
    name: Token,
    known: Option<u32>,
) -> Stopping<Field> {
    let written = check.state.statement().token_text(name);
    let Some(of) = check.pointed(at.type_())? else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    let no_such_field = |check: &mut Walking<'_>| {
        check.state.error_found_by(
            Code::NoSuchField,
            "memory.md",
            luminus_checker_state::checker::token(name),
            Message::new("the cell has no field `{name}`")
                .with("name", luminus_diagnostics::Value::Text(written.to_owned())),
        )
    };
    // A record, or the record of the constructor the token at the
    // address states: in the branch `.C` of a `match` on the address, or
    // after a write of `.C(...)` (`language/memory.md`, A variant in a
    // cell).
    let (found, stated) = match check.cell_record(of)? {
        Some(record) => (
            luminus_checker_report::printer::constructor_field_signs(check, record, None)?,
            true,
        ),
        None => {
            let address = check.value(&at)?;
            let stated = match known {
                Some(known) => Some(known),
                None => {
                    luminus_checker_tokens::address::stated_constructor(check, node, of, address)?
                }
            };
            match stated {
                Some(constructor) => (
                    luminus_checker_report::printer::constructor_field_signs_at(
                        check,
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
        return Err(match !stated && check.has_constructors(of)? {
            true => check.state.error_found_by(
                Code::NoSuchField,
                "memory.md",
                luminus_checker_state::checker::token(name),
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
    let cell = match check.field_cell(of, field)? {
        luminus_rules::FieldCell::None => return Ok(Field::Content(position as u32, at)),
        cell => cell_type(check, of, field, cell)?,
    };
    let _ = node;
    let Some(pointer) = luminus_checker_tokens::moves::memory_value(check, Role::Pointer, &[cell])?
    else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    let step = check.field_address(Fresh::NEW, at, field)?;
    let address = luminus_checker_asking::parts::driven(check, step, |check, _, _| {
        Ok(check.written_typed(pointer)?)
    })?;
    Ok(Field::Cell(address))
}

/// A field with no cell of the record in the cell at `address`, read: a
/// projection of the content the access there holds, never a load. An
/// erased field is read off the content, where code runs and where
/// nothing does; a `tracked` one is the token the cut of the access takes
/// out of it (`tokens::token_of_field`), and where nothing runs it is read
/// off the content too.
pub(crate) fn content_field(
    check: &mut Walking<'_>,
    node: Node,
    address: luminus_rules::Typed,
    position: u32,
) -> Stopping<luminus_rules::Typed> {
    let Some(of) = check.pointed(address.type_())? else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    let address = check.value(&address)?;
    let no_access = |check: &mut Walking<'_>| {
        check.state.error_found_by(
            Code::NoAccessHere,
            "memory.md",
            at_node(node),
            Message::new("no access to this cell is in scope"),
        )
    };
    let Some(content) = luminus_checker_tokens::address::held_at(check, node, address)? else {
        return Err(no_access(check));
    };
    let Some(record) = check.cell_record(of)? else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    let Some(Some(value)) = luminus_checker_asking::heads::content_value(
        check,
        luminus_checker_asking::shapes::Stands::WhereTheStepStands,
        content,
    )?
    else {
        return Err(check.state.error_found_by(
            Code::ReadOfCellNotFull,
            "memory.md",
            at_node(node),
            Message::new("the cell holds no value here: write it first"),
        ));
    };
    let (mark, type_) = check.field_type(record, value, position)?;
    let class = check.class_of(type_)?;
    // Where nothing runs a `tracked` field is read off the content too:
    // nothing is moved there.
    let erased = matches!(check.standing(), luminus_rules::Standing::Erased);
    let token = !erased
        && mark != Some(luminus_rules::terms::Class::Ghost)
        && class.used_once == luminus_rules::Answer::Yes;
    if !token {
        let field = check.field_of(value, position)?;
        return Ok(check.written_typed(field)?);
    }
    match luminus_checker_tokens::address::token_of_field(check, node, address, position)? {
        Some(held) => luminus_checker_tokens::moves::written(check, &held),
        None => Err(no_access(check)),
    }
}
