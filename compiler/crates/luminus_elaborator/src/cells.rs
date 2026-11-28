//! A local with an address (`language/memory.md`, A local with an
//! address): a binder that has a cell in the frame (`places.rs`,
//! `has_cell`), and a value in no place an index is taken of, which has
//! one for its statement.
//!
//! Where it is bound the checker writes the value, with no name, then
//! `cell(T)` of `memory.lus`, opened into the address, the whole access,
//! empty, and the frame mark, each with no name, then the write of the
//! value into the cell. The name of the local stands for the address, and
//! the elaborator keeps the cell beside it (`Logs::cells`): a read by name
//! is a read of the cell (`places.rs`, `read_cell`) where code runs, and
//! the value the access in scope at the address holds where nothing runs;
//! `mutable x = e;` is `write`; `x.pointer` is the address. Each access
//! is found by the search (`tokens/`), which forgets a content of class
//! `free` where an empty cell is asked. At the end of the block, before
//! its value is given, each cell it bound ends, the last first, by
//! `end_cell` with its mark, which only `end_cell` takes (LUS4031); a cell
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
use luminus_kernel::{Fresh, Local, Shape, Value};
use luminus_syntax::{Node, Token};

use crate::elaboration::{Elab, Elaborator, Stop, node as at_node};
use crate::expression::{Operand, call_written};
use crate::roles::Role;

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
    check: &mut Elaborator<'s>,
    item: Node,
    name: Token,
    initial: Local,
) -> Elab<()> {
    let written = check.elaboration.statement.token_text(name);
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
    check: &mut Elaborator<'s>,
    item: Node,
    name: Token,
    held: Value,
) -> Elab<Local> {
    let written = check.elaboration.statement.token_text(name);
    made(check, item, Some(written), (None, held), false)
}

/// A value in no place that an index is taken of, in a cell of its own
/// for its statement (`language/memory.md`, Paths): the address.
pub(crate) fn bind_for_statement(
    check: &mut Elaborator<'_>,
    node: Node,
    value: luminus_kernel::Typed,
) -> Elab<luminus_kernel::Typed> {
    let held = value.type_();
    let value = check.value(&value)?;
    let at = made(check, node, None, (Some(value), held), true)?;
    Ok(check.variable(Fresh::NEW, at)?)
}

/// A cell made and written with `initial`, its address named `name`: as
/// statements of the block in work after the binding of a binder, and
/// in front of the statement in work for a value in no place. With no
/// `initial` it is left empty.
fn made<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    name: Option<&'s str>,
    (initial, held): (Option<Value>, Value),
    of_statement: bool,
) -> Elab<Local> {
    // A `type` applied is held at the some-type that leaves out its
    // positional value parameters, its value packed.
    let (held, packed) = match crate::some::of_cell(check, held)? {
        Some((some, _)) => (some, true),
        None => (held, false),
    };
    let cell = role(check, node, Role::FrameCell)?;
    let write = role(check, node, Role::Write)?;
    let cell_call = move |check: &mut Elaborator<'s>| {
        let typed = check.walked_apart(|check| Ok::<_, Stop>(check.written_typed(held)?))?;
        let cell = cell.clone_walked(check)?;
        call_written(
            check,
            node,
            cell,
            vec![(Some("T"), Operand::Walked { node, part: typed })],
        )
    };
    let write_call = move |check: &mut Elaborator<'s>, at: Local, initial: Value| {
        let write = write.clone_walked(check)?;
        let address = check.walked_apart(|check| Ok::<_, Stop>(check.variable(Fresh::NEW, at)?))?;
        let given = check.walked_apart(|check| {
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
    let made = match of_statement {
        true => {
            let began = check.began();
            let call = cell_call(check)?;
            in_front(check, node, &began, call, 3)?
        }
        false => {
            let mut walk = cell_call;
            let whole = crate::statements::bind_walked_value(check, node, &mut walk)?;
            let Value::Local(whole) = whole else {
                return Err(luminus_kernel::Wrong::Malformed.into());
            };
            crate::statements::opened_statement(check, whole, &[name, None, None])?
        }
    };
    let [at, _access, mark] = made[..] else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    check.elaboration.logs.cells.insert(
        at,
        Cell {
            mark,
            held,
            of_statement,
        },
    );
    match (initial, of_statement) {
        (None, _) => {}
        (Some(initial), true) => {
            let began = check.began();
            let call = write_call(check, at, initial)?;
            in_front(check, node, &began, call, 1)?;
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
    check: &mut Elaborator<'_>,
    node: Node,
    began: &luminus_kernel::Began,
    call: luminus_kernel::Typed,
    count: usize,
) -> Elab<Vec<Local>> {
    match crate::front::opened(check, node, began, call, count)? {
        Some(names) => Ok(names),
        None => Err(check.elaboration.error_found_by(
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
pub(crate) fn bound_since(check: &Elaborator<'_>, depth: usize) -> bool {
    check.elaboration.scope[depth.min(check.elaboration.scope.len())..]
        .iter()
        .any(|entry| matches!(entry.local, Value::Local(local) if cell_of(check, local).is_some()))
}

/// Whether a cell ends where a path leaves to `depth` with `value`: one
/// was bound since, or the value indexes, and may index a value in no
/// place, whose cell ends before the value is given.
pub(crate) fn ending(check: &Elaborator<'_>, depth: usize, value: Option<Node>) -> bool {
    bound_since(check, depth) || value.is_some_and(|value| crate::places::indexes(check, value))
}

/// The cell a local is the address of; none for any other.
pub(crate) fn cell_of(check: &Elaborator<'_>, local: Local) -> Option<Cell> {
    check.elaboration.logs.cells.get(&local).copied()
}

/// A read by name of a local with an address: where code runs, `read` or
/// `move_out` at its address by the class of what it holds, bound in
/// front; where nothing runs, the value the access at its address holds.
pub(crate) fn read(
    check: &mut Elaborator<'_>,
    node: Node,
    at: Local,
    cell: Cell,
) -> Elab<luminus_kernel::Typed> {
    if matches!(check.standing(), luminus_kernel::Standing::Erased) {
        let Some(held) = crate::tokens::held_at(check, Value::Local(at))? else {
            return Err(check.elaboration.error_found_by(
                Code::NoAccessHere,
                "memory.md",
                at_node(node),
                Message::new("no access to the cell of this local is in scope"),
            ));
        };
        let Some(value) = initialized(check, held)? else {
            return Err(check.elaboration.error_found_by(
                Code::ReadOfCellNotFull,
                "memory.md",
                at_node(node),
                Message::new("the cell of this local holds no value here: write it first"),
            ));
        };
        // A cell of a some-type holds the value packed.
        let value = match crate::some::fields(check, cell.held)? {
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
    check: &mut Elaborator<'s>,
    item: Node,
    at: Local,
    value: Node,
) -> Elab<()> {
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
pub(crate) fn ended<'s>(check: &mut Elaborator<'s>, node: Node, depth: usize) -> Elab<()> {
    let ending = ended_at(check, node, depth, false)?;
    for at in ending {
        check.elaboration.logs.cells.remove(&at);
    }
    Ok(())
}

/// The ends of the cells of values in no place bound since the scope
/// stood at `depth`, where their statement ends; they are no cells after
/// it.
pub(crate) fn ended_with_statement<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    depth: usize,
) -> Elab<()> {
    for at in ended_at(check, node, depth, true)? {
        check.elaboration.logs.cells.remove(&at);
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
    check: &mut Elaborator<'s>,
    node: Node,
    depth: usize,
    of_statement: bool,
) -> Elab<Vec<Local>> {
    let lent = match check.elaboration.context.last::<crate::front::Front>() {
        Some(crate::front::Front::Writing(writing)) => writing.lent,
        Some(crate::front::Front::Body(_, _, _, lent)) => *lent,
        _ => false,
    };
    let ending: Vec<(Local, Cell)> = check.elaboration.scope[depth..]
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
        let mut walk = move |check: &mut Elaborator<'s>| {
            let end = end.clone_walked(check)?;
            let address =
                check.walked_apart(|check| Ok::<_, Stop>(check.variable(Fresh::NEW, at)?))?;
            let mark = check
                .walked_apart(|check| Ok::<_, Stop>(check.variable(Fresh::NEW, cell.mark)?))?;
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
        let since = crate::unify::Since::begin(check);
        crate::statements::bind_walked(check, node, &mut walk)?;
        crate::unify::settle_statement(check, since)?;
        if lent && cell.of_statement && !of_statement {
            check.elaboration.logs.cells.remove(&at);
        }
        ended.push(at);
    }
    Ok(ended)
}

/// A write of a cell as a statement, `walk` its call, and the statement
/// that opens what it gives back: the access is a local of its own, which
/// a loop carries as it is.
pub(crate) fn written_statement<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    mut walk: impl FnMut(&mut Elaborator<'s>) -> Elab<luminus_kernel::Typed>,
) -> Elab<()> {
    let whole = crate::statements::bind_walked_value(check, node, &mut walk)?;
    let Value::Local(whole) = whole else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    crate::statements::opened_statement(check, whole, &[None])?;
    Ok(())
}

/// A member of the library found once and walked at each call.
#[derive(Clone, Copy)]
pub(crate) struct Library<'s> {
    block: &'s std::sync::Arc<luminus_terms::Block>,
    member: luminus_terms::Member,
}

impl<'s> Library<'s> {
    pub(crate) fn clone_walked(self, check: &mut Elaborator<'s>) -> Elab<luminus_kernel::Typed> {
        crate::resolve::member(check, self.block, self.member)
    }
}

/// The member that plays a role a local with an address reads; LUS1004,
/// naming the form, where the run has none.
pub(crate) fn role<'s>(check: &mut Elaborator<'s>, node: Node, name: Role) -> Elab<Library<'s>> {
    match check.elaboration.role(name) {
        Some((block, member)) => Ok(Library { block, member }),
        None => Err(crate::literals::missing(
            check,
            node,
            name,
            "a local with an address",
        )),
    }
}

/// The value of a content written `.Initialized(v)`; none for any other.
fn initialized(check: &mut Elaborator<'_>, content: Value) -> Elab<Option<Value>> {
    let weak = check.weak_head(content)?;
    let (Shape::Rigid(written, Some(fields)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    let Some((block, member)) = check.elaboration.role(Role::Content) else {
        return Ok(None);
    };
    let initialized = check
        .elaboration
        .constructors(Some(block), member)
        .and_then(|constructors| constructors.get(1))
        .map(|constructor| constructor.member);
    if Some(written.member) != initialized || fields.count() != 2 {
        return Ok(None);
    }
    Ok(Some(check.argument_at(fields, 1)?))
}

/// The address of the field `name` of the record in the cell at `at`
/// (`language/memory.md`, A record in a cell): of type `Pointer` of the
/// cell of the field, written by the kernel's rule (`Check::field_address`).
/// The field is read off the record of the frame of the cell, so a path
/// goes through a some-type to its value.
pub(crate) fn field_address(
    check: &mut Elaborator<'_>,
    node: Node,
    at: luminus_kernel::Typed,
    name: Token,
) -> Elab<luminus_kernel::Typed> {
    match field(check, node, at, name)? {
        Field::Cell(address) => Ok(address),
        Field::Content(..) => Err(check.elaboration.error(
            Code::NotAPlace,
            crate::elaboration::token(name),
            Message::new("an erased or `tracked` field has no cell, and so no address"),
        )),
    }
}

/// What a field of the record in a cell is: a cell, at its address, or,
/// erased or `tracked`, a field of the content only, by its number, with
/// the address of the record given back (`language/memory.md`, A record
/// in a cell).
pub(crate) enum Field {
    Cell(luminus_kernel::Typed),
    Content(u32, luminus_kernel::Typed),
}

/// The field `name` of the record in the cell at `at`: the address of its
/// cell (`field_address`), or its number where it has none.
pub(crate) fn field(
    check: &mut Elaborator<'_>,
    node: Node,
    at: luminus_kernel::Typed,
    name: Token,
) -> Elab<Field> {
    field_of(check, node, at, name, None)
}

/// The field `name` of the record in the cell at `at`, of the constructor
/// `known` where the caller knows it, else of the one a token at the cell
/// states.
pub(crate) fn field_of(
    check: &mut Elaborator<'_>,
    node: Node,
    at: luminus_kernel::Typed,
    name: Token,
    known: Option<u32>,
) -> Elab<Field> {
    let written = check.elaboration.statement.token_text(name);
    let Some(of) = check.pointed(at.type_())? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let no_such_field = |check: &mut Elaborator<'_>| {
        check.elaboration.error_found_by(
            Code::NoSuchField,
            "memory.md",
            crate::elaboration::token(name),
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
            crate::expression::constructor_field_signs(check, record, None)?,
            true,
        ),
        None => {
            let address = check.value(&at)?;
            let stated = match known {
                Some(known) => Some(known),
                None => crate::tokens::stated_constructor(check, of, address)?,
            };
            match stated {
                Some(constructor) => (
                    crate::expression::constructor_field_signs_at(check, of, constructor)?,
                    true,
                ),
                None => (None, false),
            }
        }
    };
    let Some((fields, signs)) = found else {
        return Err(match !stated && check.has_constructors(of)? {
            true => check.elaboration.error_found_by(
                Code::NoSuchField,
                "memory.md",
                crate::elaboration::token(name),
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
    let field = luminus_kernel::FieldAt {
        constructor: fields.constructor,
        field: position as u32,
    };
    let cell = match check.field_cell(of, field)? {
        luminus_kernel::FieldCell::None => return Ok(Field::Content(position as u32, at)),
        cell => cell_type(check, of, field, cell)?,
    };
    let _ = node;
    let Some(pointer) = crate::tokens::memory_value(check, Role::Pointer, &[cell])? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let step = check.field_address(Fresh::NEW, at, field)?;
    let address =
        crate::parts::driven(check, step, |check, _, _| Ok(check.written_typed(pointer)?))?;
    Ok(Field::Cell(address))
}

/// A field with no cell of the record in the cell at `address`, read: a
/// projection of the content the access there holds, never a load. An
/// erased field is read off the content, where code runs and where
/// nothing does; a `tracked` one is the token the cut of the access takes
/// out of it (`tokens::token_of_field`), and where nothing runs it is read
/// off the content too.
pub(crate) fn content_field(
    check: &mut Elaborator<'_>,
    node: Node,
    address: luminus_kernel::Typed,
    position: u32,
) -> Elab<luminus_kernel::Typed> {
    let Some(of) = check.pointed(address.type_())? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let address = check.value(&address)?;
    let no_access = |check: &mut Elaborator<'_>| {
        check.elaboration.error_found_by(
            Code::NoAccessHere,
            "memory.md",
            at_node(node),
            Message::new("no access to this cell is in scope"),
        )
    };
    let Some(content) = crate::tokens::held_at(check, address)? else {
        return Err(no_access(check));
    };
    let Some(record) = check.cell_record(of)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let Some(Some(value)) = check.content_value(content)? else {
        return Err(check.elaboration.error_found_by(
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
    let erased = matches!(check.standing(), luminus_kernel::Standing::Erased);
    let token = !erased
        && mark != Some(luminus_terms::Class::Ghost)
        && class.used_once == luminus_kernel::Answer::Yes;
    if !token {
        let field = check.field_of(value, position)?;
        return Ok(check.written_typed(field)?);
    }
    match crate::tokens::token_of_field(check, node, address, position)? {
        Some(held) => crate::tokens::written(check, &held),
        None => Err(no_access(check)),
    }
}

/// The cell type of a field of the record of the frame of the cell type
/// `of`: its type where it mentions nothing, and otherwise the some-type
/// of what it mentions, each erased, then the field, written through the
/// rule of a tuple type (`luminus_kernel`, `cells.rs`).
pub(crate) fn cell_type(
    check: &mut Elaborator<'_>,
    of: Value,
    field: luminus_kernel::FieldAt,
    cell: luminus_kernel::FieldCell,
) -> Elab<Value> {
    let luminus_kernel::FieldCell::Mentions = cell else {
        return match cell {
            luminus_kernel::FieldCell::Type(type_) => Ok(type_),
            _ => Err(luminus_kernel::Wrong::Malformed.into()),
        };
    };
    let count = check.cell_binder_types(of, field, &[])?.len();
    let depth = check.elaboration.scope.len();
    let bound = std::cell::RefCell::new(Vec::with_capacity(count));
    let typed = crate::signatures::tuple_type_driven(
        check,
        count,
        |check, position, _| {
            let given = bound.borrow().clone();
            let types = check.cell_binder_types(of, field, &given)?;
            let type_ = *types
                .get(position)
                .ok_or(luminus_kernel::Wrong::Malformed)?;
            let last = position + 1 == count;
            let mark = (!last).then_some(luminus_terms::Class::Ghost);
            // The value of a some-type is named `self` (`some.rs`).
            let name = last.then(|| check.writer_mut().name("self"));
            Ok::<_, Stop>(luminus_kernel::BinderPart {
                name,
                mark,
                constant: false,
                type_: check.written_typed(type_)?,
            })
        },
        |_, _, _, _| Ok(luminus_kernel::DefaultPart::Written),
        |check, position, variable| {
            // Each binder is in scope for the types of those after it.
            let mark = (position + 1 < count).then_some(luminus_terms::Class::Ghost);
            check.elaboration.enter_marked(None, variable, mark);
            bound.borrow_mut().push(variable);
        },
    );
    check.elaboration.leave(depth);
    Ok(check.value(&typed?)?)
}
