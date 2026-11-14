//! A local with an address (`language/memory.md`, A local with an
//! address): a local whose `.pointer` or an index of it is taken in its
//! scope, or whose type holds an array, is a cell in the frame.
//!
//! Where it is bound the checker writes the value, with no name, then
//! `cell(T)` of `memory.lus`, opened into the address, the whole access,
//! empty, and the frame mark, each with no name, then the write of the
//! value into the cell. The name of the local stands for the address, and
//! the elaborator keeps the cell beside it (`Elaboration::cells`): a read
//! by name is `read` or `move_out` at the address where code runs, and the
//! value the access in scope at the address holds where nothing runs;
//! `mutable x = e;` is `write`; `x.pointer` is the address. Each access
//! is found by the search (`tokens.rs`), which forgets a content of class
//! `free` where an empty cell is asked. At the end of the block, before
//! its value is given, each cell it bound ends, the last first, by
//! `end_cell` with its mark, which only `end_cell` takes (LUS4031).
//!
//! Every way a path leaves a block that bound a cell ends the cell on that
//! path, after the value of the path is named (`paths.rs`). A write opens
//! what it gives back, so the access is a local of its own, which a loop
//! carries as it is.
//!
//! A field of an address that `.pointer` ends, maybe after more fields, is
//! the address of the field (`field_address`), read off the record of the
//! frame of the cell. `.pointer` of a field of a local is not read yet
//! (`expression.rs`).
//!
//! Not here: a field of a cell, which the cut by field reaches.
//!
//! Time: O(the statements after the binding) to tell a local has an
//! address, each read of its syntax once; O(1) calls for each binding,
//! read, write and end beside their walks.

use luminus_diagnostics::{Code, Message};
use luminus_kernel::{Fresh, Local, Shape, Value};
use luminus_syntax::{Expression, Node, NodeKind, Postfix, StatementForm, Token};
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab, Stop, node as at_node};
use crate::expression::{Operand, call_written};
use crate::library::Name;

/// The cell of a local with an address, kept beside its address.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Cell {
    /// The frame mark of the cell, which its end takes.
    pub(crate) mark: Local<Unknown>,
    /// The type it holds.
    pub(crate) held: Value<Unknown>,
}

/// Whether the statements after a binding take the address of the local
/// `name`, or an index of it: a place whose head is the name and whose
/// steps, fields alone before, end in `.pointer` or hold an index. A
/// statement of the block that binds the name again ends its scope.
pub(crate) fn address_taken(check: &Ck<'_>, name: &str, rest: &[Node]) -> bool {
    let statement = check.run().statement;
    for &item in rest {
        let mut work = vec![item];
        while let Some(at) = work.pop() {
            match statement.kind(at) {
                // A function written in the block reads the local around
                // it: its address is taken where it is.
                NodeKind::Operand => {
                    if let Expression::Operand { primary, postfixes } = statement.expression(at)
                        && let Expression::Name(head) = statement.expression(primary)
                        && statement.token_text(head) == name
                    {
                        for postfix in postfixes.map(|postfix| statement.postfix(postfix)) {
                            match postfix {
                                Postfix::Field(_) => {}
                                Postfix::Pointer | Postfix::Index(_) => return true,
                                _ => break,
                            }
                        }
                    }
                }
                NodeKind::Write => {
                    if let StatementForm::Write {
                        name: written,
                        steps,
                        ..
                    } = statement.statement(at)
                        && statement.token_text(written) == name
                        && steps
                            .map(|step| statement.postfix(step))
                            .any(|step| matches!(step, Postfix::Index(_)))
                    {
                        return true;
                    }
                }
                _ => {}
            }
            work.extend(statement.children(at));
        }
        if let StatementForm::Definition { name: bound, .. } = statement.statement(item)
            && statement.token_text(bound) == name
        {
            return false;
        }
    }
    false
}

/// Whether a type holds an array that is no field held erased and is not
/// behind an address: its value is a cell in the frame.
pub(crate) fn holds_array(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<bool> {
    Ok(crate::arrays::array_type(check, type_)?.is_some())
}

/// Binds the local `name` to a cell in the frame that holds `initial`, a
/// local bound with no name: the cell, opened, and the write of the value.
pub(crate) fn bind<'s>(
    check: &mut Ck<'s>,
    item: Node,
    name: Token,
    initial: Local<Unknown>,
) -> Elab<()> {
    let held = check.local_type(initial);
    let home = home(check, item)?;
    let cell = library_in(check, item, Name::FrameCell, home)?;
    let typed = check.walked_apart(|check| Ok::<_, Stop>(check.written_typed(held)?))?;
    // The address is the name of the local from here on.
    let written = check.run().statement.token_text(name);
    let made = opened_call(
        check,
        item,
        cell,
        vec![(
            Some("T"),
            Operand::Walked {
                node: item,
                part: typed,
            },
        )],
        &[Some(written), None, None],
    )?;
    let [at, _access, mark] = made[..] else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    check.run_mut().logs.cells.insert(at, Cell { mark, held });
    write(check, item, at, move |check| {
        Ok(check.variable(Fresh::NEW, initial)?)
    })?;
    Ok(())
}

/// Whether a cell was bound since the scope stood at `depth`.
pub(crate) fn bound_since(check: &Ck<'_>, depth: usize) -> bool {
    check.run().scope[depth.min(check.run().scope.len())..]
        .iter()
        .any(|entry| matches!(entry.local, Value::Local(local) if cell_of(check, local).is_some()))
}

/// The cell a local is the address of; none for any other.
pub(crate) fn cell_of(check: &Ck<'_>, local: Local<Unknown>) -> Option<Cell> {
    check.run().logs.cells.get(&local).copied()
}

/// A read by name of a local with an address: where code runs, `read` or
/// `move_out` at its address by the class of what it holds, bound in
/// front; where nothing runs, the value the access at its address holds.
pub(crate) fn read(
    check: &mut Ck<'_>,
    node: Node,
    at: Local<Unknown>,
    cell: Cell,
) -> Elab<luminus_kernel::Typed<Unknown>> {
    if matches!(check.standing(), luminus_kernel::Standing::Erased) {
        let Some(held) = crate::tokens::held_at(check, Value::Local(at))? else {
            return Err(check.run_mut().error(
                Code::NoAccessHere,
                at_node(node),
                Message::new("no access to the cell of this local is in scope"),
            ));
        };
        let Some(value) = initialized(check, held)? else {
            return Err(check.run_mut().error(
                Code::ReadOfCellNotFull,
                at_node(node),
                Message::new("the cell of this local holds no value here: write it first"),
            ));
        };
        return Ok(check.written_typed(value)?);
    }
    let class = check.class_of(cell.held)?;
    let free = class.in_program == luminus_kernel::Answer::Yes
        && class.used_once == luminus_kernel::Answer::No;
    let name = if free { Name::Read } else { Name::MoveOut };
    let home = home(check, node)?;
    let function = library_in(check, node, name, home)?.clone_walked(check)?;
    let began = check.began();
    let address = check.walked_apart(|check| Ok::<_, Stop>(check.variable(Fresh::NEW, at)?))?;
    let read = call_written(
        check,
        node,
        function,
        vec![(
            Some("at"),
            Operand::Walked {
                node,
                part: address,
            },
        )],
    )?;
    opened_in_front(check, node, &began, read, 3)
}

/// `x[i]` where `x` is an address of an array, the address of a local
/// with an address included: `read_at` or `move_out_at` at it by the
/// class of the element, bound in front, which gives the element; with
/// `pointer`, `index`, which gives the element's address. Where nothing
/// runs an index reads nothing (LUS2011).
pub(crate) fn element(
    check: &mut Ck<'_>,
    node: Node,
    head: Local<Unknown>,
    index: Node,
    pointer: bool,
) -> Elab<luminus_kernel::Typed<Unknown>> {
    let array = check.walked_apart(|check| Ok::<_, Stop>(check.variable(Fresh::NEW, head)?))?;
    if matches!(check.standing(), luminus_kernel::Standing::Erased) && !pointer {
        return Err(check.run_mut().error(
            Code::NoSuchField,
            at_node(node),
            Message::new(
                "where nothing runs an index reads nothing: name the cell through its access, `content_at(cells, i)`",
            ),
        ));
    }
    let Some(home) = crate::operators::pointer_home(check, array.type_())? else {
        return Err(check.run_mut().error(
            Code::NoSuchField,
            at_node(node),
            Message::new(
                "an index reaches an element through the address of an array, and this is none",
            ),
        ));
    };
    let target = pointed(check, array.type_())?;
    let element = crate::arrays::array_type(check, target)?;
    let Some(element) = element else {
        return Err(check.run_mut().error(
            Code::NoSuchField,
            at_node(node),
            Message::new(
                "an index reaches an element of an array, and this is the address of none",
            ),
        ));
    };
    let name = if pointer {
        Name::IndexOf
    } else {
        let class = check.class_of(element.held)?;
        let free = class.in_program == luminus_kernel::Answer::Yes
            && class.used_once == luminus_kernel::Answer::No;
        if free { Name::ReadAt } else { Name::MoveOutAt }
    };
    let function = library_in(check, node, name, home)?.clone_walked(check)?;
    let began = check.began();
    let at = array;
    let call = call_written(
        check,
        node,
        function,
        vec![
            (Some("at"), Operand::Walked { node, part: at }),
            (Some("i"), Operand::Node(index)),
        ],
    )?;
    opened_in_front(check, node, &began, call, if pointer { 2 } else { 3 })
}

/// A call that gives a tuple whose first field is its value, bound in
/// front of the statement in work and opened there into names with none
/// written: the tokens it gives back come into scope, where the search
/// finds them. The value is the first name.
fn opened_in_front(
    check: &mut Ck<'_>,
    node: Node,
    began: &luminus_kernel::Began,
    call: luminus_kernel::Typed<Unknown>,
    count: usize,
) -> Elab<luminus_kernel::Typed<Unknown>> {
    let Some(bindings) = crate::front::opened(check, node, began, call, count)? else {
        return Err(check.run_mut().error(
            Code::OperatorCannotBeUsed,
            at_node(node),
            Message::new(
                "this takes an access, and no statement stands here to bind it in front: write it in the body of a function",
            ),
        ));
    };
    let Some(&value) = bindings.first() else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    Ok(check.variable(Fresh::NEW, value)?)
}

/// What an address points to: `T` of a `Pointer(T)`.
fn pointed(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<Value<Unknown>> {
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(_, Some(arguments)), _) = check.shape(weak)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    Ok(check.argument_at(arguments, 0)?)
}

/// `mutable x = e;` of a local with an address: the write of the value.
pub(crate) fn written<'s>(
    check: &mut Ck<'s>,
    item: Node,
    at: Local<Unknown>,
    value: Node,
) -> Elab<()> {
    write(check, item, at, |check| {
        crate::expression::infer(check, value)
    })
    .map(|_| ())
}

/// The ends of the cells bound since the scope stood at `depth`, the
/// last first, each a statement of the block in work; they are no cells
/// after it.
pub(crate) fn ended<'s>(check: &mut Ck<'s>, node: Node, depth: usize) -> Elab<()> {
    let ending = ended_at(check, node, depth)?;
    for at in ending {
        check.run_mut().logs.cells.remove(&at);
    }
    Ok(())
}

/// The ends of the cells bound since the scope stood at `depth`, the last
/// first, written where a path leaves their scope by a jump or an end of
/// a part: they stay cells on the other paths. The answer is the
/// addresses ended. O(the binders since `depth`).
pub(crate) fn ended_at<'s>(
    check: &mut Ck<'s>,
    node: Node,
    depth: usize,
) -> Elab<Vec<Local<Unknown>>> {
    let ending: Vec<(Local<Unknown>, Cell)> = check.run().scope[depth..]
        .iter()
        .rev()
        .filter_map(|entry| match entry.local {
            Value::Local(local) => cell_of(check, local).map(|cell| (local, cell)),
            _ => None,
        })
        .collect();
    let mut ended = Vec::with_capacity(ending.len());
    for (at, cell) in ending {
        let home = home(check, node)?;
        let end = library_in(check, node, Name::EndCell, home)?;
        let mut walk = move |check: &mut Ck<'s>| {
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
        crate::expression::bind_walked(check, node, &mut walk)?;
        crate::unify::settle_statement(check, since)?;
        ended.push(at);
    }
    Ok(ended)
}

/// The statement `write(at, value)`, its access found by the search, and
/// the statement that opens what it gives back: the access is a local of
/// its own, which a loop carries as it is.
fn write<'s>(
    check: &mut Ck<'s>,
    node: Node,
    at: Local<Unknown>,
    value: impl Fn(&mut Ck<'s>) -> Elab<luminus_kernel::Typed<Unknown>> + Send + Sync,
) -> Elab<()> {
    let home = home(check, node)?;
    let write = library_in(check, node, Name::Write, home)?;
    let mut walk = move |check: &mut Ck<'s>| {
        let write = write.clone_walked(check)?;
        let address = check.walked_apart(|check| Ok::<_, Stop>(check.variable(Fresh::NEW, at)?))?;
        let given = check.walked_apart(|check| value(check))?;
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
    let whole = crate::expression::bind_walked_value(check, node, &mut walk)?;
    let Value::Local(whole) = whole else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    crate::expression::opened_statement(check, whole, &[None])?;
    Ok(())
}

/// A call of a member of the library, as a statement whose value is
/// opened into `count` names with none written: the locals.
fn opened_call<'s>(
    check: &mut Ck<'s>,
    node: Node,
    function: Library<'s>,
    operands: Vec<(Option<&'static str>, Operand)>,
    names: &[Option<&'s str>],
) -> Elab<Vec<Local<Unknown>>> {
    let mut operands = Some(operands);
    let mut walk = move |check: &mut Ck<'s>| {
        let function = function.clone_walked(check)?;
        call_written(check, node, function, operands.take().unwrap_or_default())
    };
    let whole = crate::expression::bind_walked_value(check, node, &mut walk)?;
    let Value::Local(whole) = whole else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    crate::expression::opened_statement(check, whole, names)
}

/// A member of the library found once and walked at each call.
#[derive(Clone, Copy)]
pub(crate) struct Library<'s> {
    block: &'s std::sync::Arc<luminus_terms::Block>,
    member: luminus_terms::Member,
}

impl<'s> Library<'s> {
    pub(crate) fn clone_walked(self, check: &mut Ck<'s>) -> Elab<luminus_kernel::Typed<Unknown>> {
        crate::resolve::member(check, self.block, self.member)
    }
}

/// The member `name` of the module of `Pointer`.
pub(crate) fn library_in<'s>(
    check: &mut Ck<'s>,
    node: Node,
    name: Name,
    home: usize,
) -> Elab<Library<'s>> {
    match check.run_mut().library_member_in(name, home) {
        Some((block, member)) => Ok(Library { block, member }),
        None => Err(crate::literals::missing(
            check,
            node,
            name,
            "a local with an address",
        )),
    }
}

/// The address of a block of the module of `Pointer`: the file's own
/// where it is that module, or the module of memory the run reached.
pub(crate) fn home(check: &mut Ck<'_>, node: Node) -> Elab<usize> {
    let now = check.run().statement_index;
    let found = check
        .run_mut()
        .library_member_of(
            crate::names::LibraryModule::Memory,
            Name::Pointer,
            Some(now),
        )
        .map(|(block, _)| std::sync::Arc::as_ptr(block) as usize);
    found.ok_or_else(|| {
        crate::literals::missing(check, node, Name::Pointer, "a local with an address")
    })
}

/// The value of a content written `.Initialized(v)`; none for any other.
fn initialized(check: &mut Ck<'_>, content: Value<Unknown>) -> Elab<Option<Value<Unknown>>> {
    let weak = check.weak_head(content)?;
    let (Shape::Rigid(written, Some(fields)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    let now = check.run().statement_index;
    let Some((block, member)) = check.run_mut().library_member(Name::Content, Some(now)) else {
        return Ok(None);
    };
    let initialized = check
        .run()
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
    check: &mut Ck<'_>,
    node: Node,
    at: luminus_kernel::Typed<Unknown>,
    name: Token,
) -> Elab<luminus_kernel::Typed<Unknown>> {
    let written = check.run().statement.token_text(name);
    let Some(of) = check.pointed(at.type_())? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let no_such_field = |check: &mut Ck<'_>| {
        check.run_mut().error(
            Code::NoSuchField,
            crate::elaboration::token(name),
            Message::new("the cell has no field `{name}`")
                .with("name", luminus_diagnostics::Value::Text(written.to_owned())),
        )
    };
    let Some(record) = check.cell_record(of)? else {
        return Err(no_such_field(check));
    };
    let position = crate::expression::field_signs(check, record)?.and_then(|(_, signs)| {
        signs
            .iter()
            .position(|field| field.name.as_deref() == Some(written))
    });
    let Some(position) = position else {
        return Err(no_such_field(check));
    };
    let cell = match check.field_cell(of, position as u32)? {
        luminus_kernel::FieldCell::None => {
            return Err(check.run_mut().error(
                Code::NotAPlace,
                crate::elaboration::token(name),
                Message::new("an erased or `tracked` field has no cell, and so no address"),
            ));
        }
        cell => cell_type(check, of, position as u32, cell)?,
    };
    let _ = node;
    let Some(pointer) = crate::tokens::memory_value(check, Name::Pointer, &[cell])? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    check.field_address(Fresh::NEW, at, position as u32, |check| {
        Ok::<_, Stop>(check.written_typed(pointer)?)
    })
}

/// Whether the cell an address of type `type_` points to is a record with
/// a field `name`.
pub(crate) fn has_field(check: &mut Ck<'_>, type_: Value<Unknown>, name: Token) -> Elab<bool> {
    let Some(of) = check.pointed(type_)? else {
        return Ok(false);
    };
    let Some(record) = check.cell_record(of)? else {
        return Ok(false);
    };
    let written = check.run().statement.token_text(name);
    Ok(
        crate::expression::field_signs(check, record)?.is_some_and(|(_, signs)| {
            signs
                .iter()
                .any(|field| field.name.as_deref() == Some(written))
        }),
    )
}

/// The cell type of a field of the record of the frame of the cell type
/// `of`: its type where it mentions nothing, and otherwise the some-type
/// of what it mentions, each erased, then the field, written through the
/// rule of a tuple type (`luminus_kernel`, `cells.rs`).
pub(crate) fn cell_type(
    check: &mut Ck<'_>,
    of: Value<Unknown>,
    field: u32,
    cell: luminus_kernel::FieldCell<Unknown>,
) -> Elab<Value<Unknown>> {
    let luminus_kernel::FieldCell::Mentions = cell else {
        return match cell {
            luminus_kernel::FieldCell::Type(type_) => Ok(type_),
            _ => Err(luminus_kernel::Wrong::Malformed.into()),
        };
    };
    let count = check.cell_binder_types(of, field, &[])?.len();
    let depth = check.run().scope.len();
    let bound = std::sync::Mutex::new(Vec::with_capacity(count));
    let typed = check.tuple_type(
        Fresh::NEW,
        count,
        |check, position, _| {
            let given = bound
                .lock()
                .map_err(|_| luminus_kernel::Wrong::Malformed)?
                .clone();
            let types = check.cell_binder_types(of, field, &given)?;
            let type_ = *types
                .get(position)
                .ok_or(luminus_kernel::Wrong::Malformed)?;
            let last = position + 1 == count;
            let mark = (!last).then_some(luminus_terms::Class::Ghost);
            // The value of a some-type is named `self` (`some.rs`).
            let name = last.then(|| check.run_mut().writer.name("self"));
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
            check.run_mut().enter_marked(None, variable, mark);
            if let Ok(mut variables) = bound.lock() {
                variables.push(variable);
            }
        },
    );
    check.run_mut().leave(depth);
    Ok(check.value(&typed?)?)
}
