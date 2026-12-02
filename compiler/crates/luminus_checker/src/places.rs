//! A path of the source as one place (`language/memory.md`, Paths): a root
//! and its steps, read once, with a read, a write and an address each
//! consuming it.
//!
//! **The place.** A root is a local of the scope, a value walked in no
//! place (a call, an address `.pointer` gave), or a constant, whose value
//! is in read-only static data (`language/values.md`, The address of a
//! constant). The steps are fields, indices and `.dereference`, in the
//! order written, untyped: the walk (`reach`) types each as it takes it,
//! and stands at one of five:
//!
//! - `Value`: a value held in the program, in no cell; a field is a
//!   projection, through the constructor of the value: of a record, the
//!   one a branch knows a value of several is, or the one its indices
//!   leave (`expression::project`);
//! - `Cell`: the cell at an address; a field is the address of the cell of
//!   the field (`cells::field_address`), a term;
//! - `Element`: an element of the array at an address, not reached yet,
//!   in a cell the program writes or in read-only static data;
//! - `Packed`: the cell of a field of a packed record, `Unaligned(R)`,
//!   which holds `Unaligned` of the field's type: its value is read
//!   through `unpack` and written through `pack`, and any further step
//!   takes it as a cell;
//! - `Constant`: a value inside a constant; a field is a projection, and
//!   its address, made only where it is asked, is `constant_address` of
//!   the constant then the address of each field, a value form. An index
//!   stands at an element of the constant's address, read in place
//!   through its `Frozen`; the address of an element at a closed index is
//!   `at_cell`, a value form the checker computes, and at any other is
//!   made by `index`.
//!
//! Each step decides by its kind and the type it stands at, never by what
//! follows it. A field or an index at a `Pointer` goes through it: at a
//! value the address is the value, at a cell the address held there is
//! read first, bound in front. So `vector.buffer[i]` reads the field
//! `buffer` and stands at its element `i`, and `p.dereference.x` is
//! `p.x`. An index of an array in no place binds it to a cell for its
//! statement (`cells::bind_for_statement`). A step after an element
//! reads the whole element where the use is a read and the element is
//! copied, and otherwise reaches its cell by `index`. Where nothing runs
//! no step reads memory: a step that would is LUS2011, and an address path
//! stands as a term, `x[i].pointer` as `at_cell(x, natural(i))`.
//!
//! **The consumers** match on where the walk stands: a read is `read` or
//! `move_out` at a cell, `read_at` or `move_out_at` at an element, by the
//! class of what is read, each ending in `known_read`, which takes the
//! equation of the read apart, so that the value read is the content,
//! and freezes again what a `Frozen` gave it; a write is `write` or `write_at`, or a field of
//! a local with no cell (`records.rs`); an address is the cell's, or
//! `index` of the element.
//!
//! This is rustc's MIR place, `Place { local, projection: [Deref, Field,
//! Index] }`, and C's lvalue: a new kind of step is one case of the walk
//! and one of each consumer, not a case for each way steps combine.
//!
//! **A binder with a cell** (`language/memory.md`, A local with an
//! address): a binder of any kind has a cell where a path from it takes an
//! address that is its own, `.pointer` of it or of a field of it, or an
//! index of it. The paths from each binder are read off the statement's
//! syntax once (`luminus_names`, `blocks.rs`, `Uses`); whether one goes through a `Pointer`
//! before it ends, and so takes an address the binder only holds, is told
//! here by the binder's type (`has_cell`). A local of a statement gets its
//! cell after its statement, a field a pattern of a statement binds after
//! that statement, and a parameter of a function or a lambda and a field
//! of a branch at the head of the block that is its body (`body_cells`).
//!
//! Time: O(the steps) calls of the rules for a path, each step once;
//! O(the fields of each addressing path) for a binder.

use luminus_diagnostics::{Code, Message};
use luminus_reduced::{Name, Node, NodeKind, Postfix};
use luminus_rules::{Fresh, Local, Subject, Typed, Value};

use crate::layer::Walking;
use luminus_checker_asking::operands::Operand;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_names::role_table::Role;

/// A step of a path, as written.
#[derive(Clone, Copy)]
pub(crate) enum Step {
    Field(Name),
    Index(Node),
    Dereference,
}

impl Step {
    /// The step a postfix is; none for a postfix that ends a place.
    pub(crate) fn of(postfix: Postfix<'_>) -> Option<Self> {
        match postfix {
            Postfix::Field(name) => Some(Self::Field(name)),
            Postfix::Index(index) => Some(Self::Index(index)),
            Postfix::Dereference => Some(Self::Dereference),
            Postfix::Call(_)
            | Postfix::Pointer
            | Postfix::Break
            | Postfix::Constructor
            | Postfix::Error => None,
        }
    }
}

/// Where a place starts.
pub(crate) enum Root {
    /// A local of the scope, with a cell or with none.
    Local(Local),
    /// A value in no place.
    Value(Typed),
    /// A constant, whose value is in read-only static data: its value,
    /// and the name it is written by.
    Constant { value: Typed, name: Node },
}

/// A path read off the source: its root and its steps, each with the
/// subject of its rule.
pub(crate) struct Place {
    pub(crate) root: Root,
    pub(crate) steps: Vec<(Step, Subject)>,
}

/// What a place is walked for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Use {
    Read,
    Write,
    Address,
}

/// Where the walk of a place stands.
enum At {
    Value(Typed),
    Cell(Typed),
    /// The cell of a field of a packed record, which holds `Unaligned` of
    /// the field's type: read through `unpack`, written through `pack`,
    /// and a cell to any further step.
    Packed(Typed),
    Element(Typed, Node, Data),
    /// A value inside a constant: the value, the name of the constant,
    /// and the fields from the constant to it, by which its address is
    /// made where it is asked.
    Constant {
        value: Typed,
        name: Node,
        fields: Vec<Name>,
    },
}

/// Where the array an element is of lies.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Data {
    /// In a cell the program writes.
    Written,
    /// In read-only static data: an element's address is a value form.
    ReadOnly,
}

/// A field step after what stands for a type, where the walk of a place
/// stops: it names a constructor of that type (`language/syntax.md`,
/// Application, A constructor with its type), and the steps after it are
/// of the value that constructor builds.
pub(crate) struct Named {
    /// What stands before the dot.
    pub(crate) type_: Typed,
    pub(crate) name: Name,
    pub(crate) rest: Vec<(Step, Subject)>,
}

/// What the walk of a place reaches: where it stands, or a field step
/// after what stands for a type.
enum Reached {
    At(At),
    Named(Named),
}

/// What an operand reads of a place: its value or its address, or the
/// first field step of it after what stands for a type.
pub(crate) enum Read {
    Typed(Typed),
    Named(Named),
}

/// The value a place holds, where a value is expected, or the first field
/// step of it after what stands for a type.
pub(crate) fn read_or_named(check: &mut Walking<'_>, node: Node, place: Place) -> Stopping<Read> {
    match reach(check, node, place, Use::Read, true)? {
        Reached::At(at) => read_at(check, node, at).map(Read::Typed),
        Reached::Named(named) => Ok(Read::Named(named)),
    }
}

/// The address of a place, or the first field step of it after what
/// stands for a type.
pub(crate) fn address_or_named(
    check: &mut Walking<'_>,
    node: Node,
    place: Place,
) -> Stopping<Read> {
    match reach(check, node, place, Use::Address, true)? {
        Reached::At(at) => address_at(check, node, at).map(Read::Typed),
        Reached::Named(named) => Ok(Read::Named(named)),
    }
}

/// The value where a walk stands.
fn read_at(check: &mut Walking<'_>, node: Node, at: At) -> Stopping<Typed> {
    match at {
        At::Value(value) | At::Constant { value, .. } => Ok(value),
        At::Cell(at) => read_cell(check, node, at),
        At::Packed(at) => {
            let packed = read_cell(check, node, at)?;
            packing(check, node, Role::Unpack, packed)
        }
        At::Element(at, index, _) => element_read(check, node, at, index),
    }
}

/// `pack` or `unpack` of a value, by the role.
fn packing(check: &mut Walking<'_>, node: Node, role: Role, value: Typed) -> Stopping<Typed> {
    let function = crate::cells::role(check, node, role)?.clone_walked(check)?;
    let value = check.value(&value)?;
    let item = luminus_checker_tokens::moves::value_operand(check, node, value)?;
    crate::expression::call_written(check, node, function, vec![(Some("item"), item)])
}

/// The address where a walk stands, `.pointer` (LUS2038 where it is no
/// place).
fn address_at(check: &mut Walking<'_>, node: Node, at: At) -> Stopping<Typed> {
    match at {
        At::Cell(at) | At::Packed(at) => Ok(at),
        At::Element(at, index, data) => element_address(check, node, at, index, data),
        At::Constant { name, fields, .. } => constant_cell(check, node, name, &fields),
        At::Value(_) => Err(no_place(check, node)),
    }
}

/// `mutable place = value;` of a place with steps: the cell or the
/// element written, or a field of a local with no cell (`records.rs`).
pub(crate) fn write(
    check: &mut Walking<'_>,
    item: Node,
    place: Place,
    value: Node,
) -> Stopping<()> {
    if let Root::Local(local) = place.root
        && crate::cells::cell_of(check, local).is_none()
        && let Some(fields) = fields_held(check, local, &place.steps)?
    {
        return crate::records::path_written(check, item, local, &fields, value);
    }
    let Reached::At(at) = reach(check, item, place, Use::Write, false)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    match at {
        At::Cell(at) => write_cell(check, item, at, value, false),
        At::Packed(at) => write_cell(check, item, at, value, true),
        At::Element(at, index, _) => element_written(check, item, at, index, value),
        At::Value(_) | At::Constant { .. } => Err(luminus_rules::Wrong::malformed().into()),
    }
}

/// The fields of a path from a local with no cell that go through no
/// `Pointer`, so name fields of records the local holds in the program;
/// none for any other path.
fn fields_held(
    check: &mut Walking<'_>,
    local: Local,
    steps: &[(Step, Subject)],
) -> Stopping<Option<Vec<Name>>> {
    let mut fields = Vec::with_capacity(steps.len());
    for (step, _) in steps {
        match step {
            Step::Field(name) => fields.push(*name),
            Step::Index(_) | Step::Dereference => return Ok(None),
        }
    }
    let path = luminus_names::blocks::Addressing {
        fields: fields.clone(),
        indexed: false,
    };
    // Fields that cross no `Pointer` are the local's own.
    Ok(own_address(check, local, &path)?.then_some(fields))
}

/// Walks the steps of a place. Where `named` stops, a field step after
/// what stands for a type stops the walk (`Named`).
fn reach(
    check: &mut Walking<'_>,
    node: Node,
    place: Place,
    used: Use,
    named: bool,
) -> Stopping<Reached> {
    let erased = check.position_here().erased();
    let mut steps = place.steps.into_iter().peekable();
    let mut at = match place.root {
        Root::Value(value) => At::Value(value),
        Root::Constant { value, name } => At::Constant {
            value,
            name,
            fields: Vec::new(),
        },
        Root::Local(local) => match crate::cells::cell_of(check, local) {
            // Where nothing runs the local is what its access holds.
            Some(cell) if erased && used != Use::Address => {
                At::Value(crate::cells::read(check, node, local, cell)?)
            }
            Some(_) => At::Cell(check.variable(Fresh::NEW, local)?),
            None => {
                // A field written of a local with no cell is the value
                // written (`records.rs`).
                if let Some((Step::Field(name), _)) = steps.peek()
                    && crate::records::any_written(check, local)
                    && let Some(number) = crate::records::field_number(check, local, *name)?
                {
                    steps.next();
                    At::Value(match crate::records::field_read(check, local, number) {
                        Some(held) => check.variable(Fresh::NEW, held)?,
                        None => {
                            let whole = check.variable(Fresh::NEW, local)?;
                            let whole =
                                luminus_checker_tokens::checked::inferred_here(check, whole)?;
                            let subject = check.subject();
                            check.projection(Fresh::NEW, whole, &subject, number)?
                        }
                    })
                } else {
                    At::Value(check.variable(Fresh::NEW, local)?)
                }
            }
        },
    };
    while let Some((step, subject)) = steps.next() {
        if named
            && let Step::Field(name) = step
            && let At::Value(value) | At::Constant { value, .. } = &at
            && crate::expression::stands_for_a_type(check, value)?
        {
            let (At::Value(value) | At::Constant { value, .. }) = at else {
                return Err(luminus_rules::Wrong::malformed().into());
            };
            let (type_, _) = crate::front::named_in_front(check, node, subject.began(), value)?;
            return Ok(Reached::Named(Named {
                type_,
                name,
                rest: steps.collect(),
            }));
        }
        at = taken(check, node, at, step, subject, used, erased)?;
    }
    Ok(Reached::At(at))
}

/// One step of the walk.
fn taken(
    check: &mut Walking<'_>,
    node: Node,
    mut at: At,
    step: Step,
    mut subject: Subject,
    used: Use,
    erased: bool,
) -> Stopping<At> {
    loop {
        at = match at {
            At::Element(array, index, data) => element(check, node, array, index, data, used)?,
            At::Packed(address) => At::Cell(address),
            At::Constant {
                value,
                name,
                mut fields,
            } => {
                let value = crate::front::named(check, node, subject.began(), value)?;
                if check.pointed(value.type_())?.is_some() {
                    // A constant that holds an address is the address.
                    at = At::Value(value);
                    continue;
                }
                return match step {
                    Step::Field(field) => {
                        let value = crate::expression::project(check, value, subject, field)?;
                        fields.push(field);
                        Ok(At::Constant {
                            value,
                            name,
                            fields,
                        })
                    }
                    Step::Index(index) => {
                        if luminus_checker_asking::library::array_type(check, value.type_())?
                            .is_none()
                        {
                            return Err(no_array(check, node));
                        }
                        if erased && used != Use::Address {
                            return Err(index_erased(check, node));
                        }
                        let array = constant_cell(check, node, name, &fields)?;
                        Ok(At::Element(array, index, Data::ReadOnly))
                    }
                    Step::Dereference => Err(no_pointer(check, node)),
                };
            }
            At::Value(value) => {
                // A value bound in front, as a call that is no term at the
                // head of a path, is read by its name: a field of it is a
                // use of that field alone, and its other fields stay in
                // scope (`language/syntax.md`, Blocks).
                let (value, in_front) =
                    crate::front::named_in_front(check, node, subject.began(), value)?;
                if in_front {
                    subject = check.subject();
                }
                if check.pointed(value.type_())?.is_some() {
                    // A step at an address goes through it. Where nothing
                    // runs only a field with no cell is read through it:
                    // it is a projection of the content, never a load
                    // (`language/memory.md`, A record in a cell).
                    if erased && used != Use::Address {
                        let Step::Field(name) = step else {
                            return Err(through_address(check, node));
                        };
                        match crate::cells::field(check, node, value, name)? {
                            crate::cells::Field::Content(position, address)
                                if used == Use::Read =>
                            {
                                return Ok(At::Value(crate::cells::content_field(
                                    check, node, address, position,
                                )?));
                            }
                            crate::cells::Field::Content(_, address)
                            | crate::cells::Field::Cell(address) => {
                                check.given_up(address);
                                return Err(through_address(check, node));
                            }
                        }
                    }
                    match step {
                        Step::Dereference => return Ok(At::Cell(value)),
                        Step::Field(_) | Step::Index(_) => {
                            at = At::Cell(value);
                            continue;
                        }
                    }
                }
                return match step {
                    Step::Field(name) => Ok(At::Value(crate::expression::project(
                        check, value, subject, name,
                    )?)),
                    Step::Index(index) => {
                        if luminus_checker_asking::library::array_type(check, value.type_())?
                            .is_none()
                        {
                            return Err(no_array(check, node));
                        }
                        if erased {
                            return Err(index_erased(check, node));
                        }
                        let cell = crate::cells::bind_for_statement(check, node, value)?;
                        Ok(At::Element(cell, index, Data::Written))
                    }
                    Step::Dereference => Err(no_pointer(check, node)),
                };
            }
            At::Cell(address) => {
                let Some(held) = check.pointed(address.type_())? else {
                    return Err(luminus_rules::Wrong::malformed().into());
                };
                if check.pointed(held)?.is_some() {
                    // The cell holds an address: it is read, and the
                    // step goes through what it holds.
                    if erased {
                        return Err(through_address(check, node));
                    }
                    let value = read_cell(check, node, address)?;
                    match step {
                        Step::Dereference => return Ok(At::Cell(value)),
                        Step::Field(_) | Step::Index(_) => {
                            at = At::Value(value);
                            continue;
                        }
                    }
                }
                return match step {
                    Step::Field(name) => {
                        match crate::cells::field(check, node, address, name)? {
                            // A field of a packed record is at alignment 1.
                            crate::cells::Field::Cell(at)
                                if check.unaligned_of(held)?.is_some() =>
                            {
                                Ok(At::Packed(at))
                            }
                            crate::cells::Field::Cell(at) => Ok(At::Cell(at)),
                            // An erased or `tracked` field is read off the
                            // content; it has no cell to address or write.
                            crate::cells::Field::Content(position, address)
                                if used == Use::Read =>
                            {
                                Ok(At::Value(crate::cells::content_field(
                                    check, node, address, position,
                                )?))
                            }
                            crate::cells::Field::Content(..) => Err(no_cell(check, node)),
                        }
                    }
                    Step::Index(index) => {
                        if luminus_checker_asking::library::array_type(check, held)?.is_none() {
                            return Err(no_array(check, node));
                        }
                        if erased && used != Use::Address {
                            return Err(index_erased(check, node));
                        }
                        Ok(At::Element(address, index, Data::Written))
                    }
                    Step::Dereference => Err(no_pointer(check, node)),
                };
            }
        };
    }
}

/// An element a further step goes into: the element read whole where the
/// use is a read and the element is copied, and its cell otherwise.
fn element(
    check: &mut Walking<'_>,
    node: Node,
    array: Typed,
    index: Node,
    data: Data,
    used: Use,
) -> Stopping<At> {
    let erased = check.position_here().erased();
    if used == Use::Read && !erased {
        let held = element_type(check, node, &array)?;
        if copied(check, held)? {
            return Ok(At::Value(element_read(check, node, array, index)?));
        }
    }
    Ok(At::Cell(element_address(check, node, array, index, data)?))
}

/// The address of a value inside a constant: `constant_address` of the
/// constant, then the address of each field down to it, a value form
/// with its `Frozen` (`language/values.md`, The address of a constant).
fn constant_cell(
    check: &mut Walking<'_>,
    node: Node,
    name: Node,
    fields: &[Name],
) -> Stopping<Typed> {
    let mut address = crate::literals::constant_address(check, node, name)?;
    for &field in fields {
        address = crate::cells::field_address(check, node, address, field)?;
    }
    Ok(address)
}

/// The type an element of the array at an address holds.
fn element_type(check: &mut Walking<'_>, node: Node, array: &Typed) -> Stopping<Value> {
    let Some(held) = check.pointed(array.type_())? else {
        return Err(no_array(check, node));
    };
    match luminus_checker_asking::library::array_type(check, held)? {
        Some(element) => Ok(element.held),
        None => Err(no_array(check, node)),
    }
}

/// A read takes apart what it read where it stands, so the content of the
/// access at its address is read there (`heads::content_value`).
fn read_where_it_stands(check: &mut Walking<'_>, node: Node, address: &Typed) -> Stopping<()> {
    let address = check.value(address)?;
    if let Some(content) = luminus_checker_tokens::address::held_at(check, node, address)? {
        luminus_checker_asking::heads::content_value(
            check,
            luminus_checker_asking::shapes::Stands::WhereTheStepStands,
            content,
        )?;
    }
    Ok(())
}

/// Whether a value of a type is copied: of class `free`.
fn copied(check: &mut Walking<'_>, type_: Value) -> Stopping<bool> {
    let class = check.class_of(type_)?;
    Ok(class.in_program == luminus_rules::Answer::Yes
        && class.used_once == luminus_rules::Answer::No)
}

/// A read of the cell at an address: `read` or `move_out` by the class of
/// what it holds, bound in front, its equation taken apart, so that the
/// value read is the content (`expression.rs`, `read_at`). A cell of a
/// some-type is read packed, and the path goes through to its value.
pub(crate) fn read_cell(check: &mut Walking<'_>, node: Node, at: Typed) -> Stopping<Typed> {
    read_where_it_stands(check, node, &at)?;
    let some = match check.pointed(at.type_())? {
        Some(held) => luminus_checker_tokens::pieces::fields(check, held)?,
        None => None,
    };
    let began = check.began();
    let value = check.value(&at)?;
    let at = luminus_checker_tokens::moves::value_operand(check, node, value)?;
    let mut typed = crate::expression::read_at(check, node, began, at)?;
    if let Some(count) = some {
        let whole = luminus_checker_tokens::checked::inferred_here(check, typed)?;
        let through = check.subject();
        typed = check.projection(Fresh::NEW, whole, &through, count as u32 - 1)?;
    }
    Ok(typed)
}

/// `read_at` or `move_out_at` of an element by the class of what it
/// holds, bound in front, which gives the element.
fn element_read(check: &mut Walking<'_>, node: Node, array: Typed, index: Node) -> Stopping<Typed> {
    read_where_it_stands(check, node, &array)?;
    let held = element_type(check, node, &array)?;
    let name = if copied(check, held)? {
        Role::ReadAt
    } else {
        Role::MoveOutAt
    };
    let began = check.began();
    let depth = check.state.scope().len();
    let made = luminus_checker_state::checker::unknowns(check).made();
    let call = element_call(check, node, name, array, Operand::Node(index))?;
    known_read(check, node, (began, depth, made), call)
}

/// What a read gives, `(got, same, access)`, bound in front from `began`
/// and opened into names with none written: the access it gives back
/// comes into scope, and the equation `same` is taken apart, so that the
/// value read is the content, by conversion (`language/memory.md`,
/// Access). Taking it apart reads where it stands what the read rests
/// on, so what the read left open, from the unknown of number `made` on,
/// as the hole that its content is full, is pressed first (`stages.rs`,
/// `press`, where the read ends as a statement): a read of a content that
/// is not full is the hole's
/// error, not the equation's. What a `Frozen` gave the read since the
/// scope stood at `depth` is frozen again after it (`paths.rs`,
/// `frozen_in_front`). The one end of every read, of a cell and of an
/// element.
pub(crate) fn known_read(
    check: &mut Walking<'_>,
    node: Node,
    (began, depth, made): (luminus_rules::Began, usize, usize),
    read: Typed,
) -> Stopping<Typed> {
    let names = opened(check, node, began, read, 3)?;
    let (Some(&value), Some(&same)) = (names.first(), names.get(1)) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let left_open: Vec<luminus_rules::terms::Unknown> = (made
        ..luminus_checker_state::checker::unknowns(check).made())
        .map(|index| {
            luminus_checker_state::checker::unknowns(check)
                .at(index)
                .unknown
        })
        .collect();
    let at = luminus_checker_tokens::stages::Boundary::statement_ends();
    luminus_checker_tokens::stages::press(check, at, &left_open)?;
    // `same` is an `Equal`, of one constructor.
    let only = luminus_rules::terms::ConstructorNumber::ONLY;
    luminus_checker_tokens::in_front::taken_apart(check, node, same, only)?;
    crate::paths::frozen_in_front(check, node, depth)?;
    Ok(check.variable(Fresh::NEW, value)?)
}

/// The address of an element: `index`, bound in front, where code runs,
/// which owes the bound; `at_cell(at, natural(i))` where nothing does.
/// In read-only static data, an element at a closed index has an address
/// the checker computes, `at_cell`, a value form, bound in front as a
/// constant where code runs (`language/values.md`, The address of a
/// constant).
fn element_address(
    check: &mut Walking<'_>,
    node: Node,
    array: Typed,
    index: Node,
    data: Data,
) -> Stopping<Typed> {
    let erased = check.position_here().erased();
    if !erased && data == Data::Written {
        let began = check.began();
        let call = element_call(check, node, Role::IndexOf, array, Operand::Node(index))?;
        return in_front(check, node, began, call, 2);
    }
    pointer(check, node, &array)?;
    let type_ = index_type(check, node, &array)?;
    let walked = luminus_rules::Typing::part_apart(check, |check| {
        let type_ = check.written_typed(type_)?;
        let expected = check.as_expected(&type_)?;
        crate::expression::check_against(check, index, expected)
    })?;
    let index = Operand::Walked {
        node: index,
        part: walked,
    };
    if erased {
        let array = operand(check, node, &array)?;
        return at_cell(check, node, array, index);
    }
    if !closed(check, &index)? {
        let began = check.began();
        let call = element_call(check, node, Role::IndexOf, array, index)?;
        return in_front(check, node, began, call, 2);
    }
    let runs = crate::front::constant_in_front(check);
    let array = operand(check, node, &array)?;
    if !runs {
        return at_cell(check, node, array, index);
    }
    let began = check.began();
    let typed = luminus_rules::Typing::computed(check, |check| at_cell(check, node, array, index))?;
    Ok(match crate::front::constant(check, node, began, typed)? {
        Ok(name) | Err(name) => name,
    })
}

/// Whether a walked index is a number the checker knows.
fn closed(check: &mut Walking<'_>, index: &Operand) -> Stopping<bool> {
    let Operand::Walked { part, .. } = index else {
        return Ok(false);
    };
    let value = check.value(part)?;
    luminus_checker_asking::shapes::literal(
        check,
        luminus_checker_asking::shapes::Stands::WhereTheStepStands,
        value,
    )
}

/// `at_cell(at, natural(i))`, the address of an element in a type.
fn at_cell(check: &mut Walking<'_>, node: Node, array: Operand, index: Operand) -> Stopping<Typed> {
    let at_cell = crate::cells::role(check, node, Role::AtCell)?;
    let natural = crate::cells::role(check, node, Role::NaturalOf)?;
    let at_cell = at_cell.clone_walked(check)?;
    let number = luminus_rules::Typing::part_apart(check, |check| {
        let natural = natural.clone_walked(check)?;
        crate::expression::call_written(check, node, natural, vec![(Some("x"), index)])
    })?;
    crate::expression::call_written(
        check,
        node,
        at_cell,
        vec![
            (Some("at"), array),
            (Some("i"), Operand::Walked { node, part: number }),
        ],
    )
}

/// The type an index is walked at: that of the binder `i` of `index` at
/// the array, read off its declaration.
fn index_type(check: &mut Walking<'_>, node: Node, array: &Typed) -> Stopping<Value> {
    let index = crate::cells::role(check, node, Role::IndexOf)?.clone_walked(check)?;
    let Some(held) = check.pointed(array.type_())? else {
        return Err(no_array(check, node));
    };
    let Some(of) = luminus_checker_asking::library::array_type(check, held)? else {
        return Err(no_array(check, node));
    };
    let at = check.value(array)?;
    let mut telescope = check.telescope(index.type_())?;
    for given in [of.held, of.length, at] {
        luminus_checker_asking::unify::give_fitted(check, &mut telescope, given)?;
    }
    Ok(check.parameter(&telescope)?)
}

/// `write_at` of an element, its access found by the search, as a
/// statement whose access comes back into scope.
fn element_written(
    check: &mut Walking<'_>,
    item: Node,
    array: Typed,
    index: Node,
    value: Node,
) -> Stopping<()> {
    pointer(check, item, &array)?;
    // A start is written in the cell of the element, as any cell is
    // started (`starts.rs`).
    if crate::starts::is_start(check.state.statement(), value) {
        let at = element_address(check, item, array, index, Data::Written)?;
        return write_cell(check, item, at, value, false);
    }
    let write = crate::cells::role(check, item, Role::WriteAt)?;
    let held = element_type(check, item, &array)?;
    let array = check.value(&array)?;
    crate::cells::written_statement(check, item, move |check| {
        let write = write.clone_walked(check)?;
        let at = luminus_checker_tokens::moves::value_operand(check, item, array)?;
        let value = held_at(check, value, held)?;
        crate::expression::call_written(
            check,
            item,
            write,
            vec![
                (Some("at"), at),
                (Some("i"), Operand::Node(index)),
                (Some("value"), value),
            ],
        )
    })
}

/// `write` of the cell at an address, its access found by the search, as
/// a statement whose access comes back into scope; where `packed`, the
/// value is walked at the field's type and written through `pack`.
pub(crate) fn write_cell(
    check: &mut Walking<'_>,
    item: Node,
    at: Typed,
    value: Node,
    packed: bool,
) -> Stopping<()> {
    pointer(check, item, &at)?;
    // A write with an entry `.Uninitialized` starts its constructor.
    if !packed && crate::starts::started(check, item, &at, value)? {
        check.given_up(at);
        return Ok(());
    }
    let write = crate::cells::role(check, item, Role::Write)?;
    let Some(held) = check.pointed(at.type_())? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let at = check.value(&at)?;
    crate::cells::written_statement(check, item, move |check| {
        let write = write.clone_walked(check)?;
        let at = luminus_checker_tokens::moves::value_operand(check, item, at)?;
        let value = match packed {
            false => held_at(check, value, held)?,
            true => {
                let part = luminus_rules::Typing::part_apart(check, |check| {
                    let pack = crate::cells::role(check, value, Role::Pack)?.clone_walked(check)?;
                    let typed = crate::expression::call_written(
                        check,
                        value,
                        pack,
                        vec![(Some("item"), Operand::Node(value))],
                    )?;
                    let type_ = check.written_typed(held)?;
                    let expected = check.as_expected(&type_)?;
                    luminus_checker_tokens::checked::checked(check, value, typed, expected)
                })?;
                Operand::Walked { node: value, part }
            }
        };
        crate::expression::call_written(
            check,
            item,
            write,
            vec![(Some("at"), at), (Some("value"), value)],
        )
    })
}

/// The value written to a cell, walked at the type the cell holds.
fn held_at(check: &mut Walking<'_>, value: Node, held: Value) -> Stopping<Operand> {
    let part = luminus_rules::Typing::part_apart(check, |check| {
        let type_ = check.written_typed(held)?;
        let expected = check.as_expected(&type_)?;
        crate::expression::check_against(check, value, expected)
    })?;
    Ok(Operand::Walked { node: value, part })
}

/// A call of a function of memory over the address of an array and an
/// index.
fn element_call(
    check: &mut Walking<'_>,
    node: Node,
    name: Role,
    array: Typed,
    index: Operand,
) -> Stopping<Typed> {
    pointer(check, node, &array)?;
    let function = crate::cells::role(check, node, name)?.clone_walked(check)?;
    let array = operand(check, node, &array)?;
    crate::expression::call_written(
        check,
        node,
        function,
        vec![(Some("at"), array), (Some("i"), index)],
    )
}

/// An address as an operand of a call the checker writes.
fn operand(check: &mut Walking<'_>, node: Node, at: &Typed) -> Stopping<Operand> {
    let value = check.value(at)?;
    luminus_checker_tokens::moves::value_operand(check, node, value)
}

/// That a part is an address (`addresses::is_address_type`).
fn pointer(check: &mut Walking<'_>, node: Node, at: &Typed) -> Stopping<()> {
    if luminus_checker_asking::addresses::is_address_type(check, at.type_())? {
        Ok(())
    } else {
        Err(no_array(check, node))
    }
}

/// A call that gives a tuple whose first field is its value, bound in
/// front of the statement in work and opened there into names with none
/// written: the tokens it gives back come into scope, where the search
/// finds them. The value is the first name.
fn in_front(
    check: &mut Walking<'_>,
    node: Node,
    began: luminus_rules::Began,
    call: Typed,
    count: usize,
) -> Stopping<Typed> {
    let bindings = opened(check, node, began, call, count)?;
    let Some(&value) = bindings.first() else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    Ok(check.variable(Fresh::NEW, value)?)
}

/// A call opened in front of the statement in work into `count` names
/// (`in_front::opened`); refused where no statement stands to bind it.
fn opened(
    check: &mut Walking<'_>,
    node: Node,
    began: luminus_rules::Began,
    call: Typed,
    count: usize,
) -> Stopping<Vec<luminus_rules::Local>> {
    let Some(bindings) = luminus_checker_tokens::in_front::opened(check, node, began, call, count)?
    else {
        return Err(crate::front::no_statement_takes(
            check,
            node,
            "a part that takes an access where no statement stands in front",
            "memory.md#access",
        ));
    };
    Ok(bindings)
}

fn no_place(check: &mut Walking<'_>, node: Node) -> Stop {
    check.state.error(
        Code::NotAPlace,
        at_node(node),
        Message::new(
            "`.pointer` names the address of a place, and this value has none: keep the value in a variable first",
        ),
    )
}

fn no_cell(check: &mut Walking<'_>, node: Node) -> Stop {
    check.state.error(
        Code::NotAPlace,
        at_node(node),
        Message::new("an erased or `tracked` field has no cell, and so no address"),
    )
}

fn no_pointer(check: &mut Walking<'_>, node: Node) -> Stop {
    check.state.error_found_by(
        Code::NoSuchField,
        "memory.md",
        at_node(node),
        Message::new(
            "`.dereference` names the cell an address points to, and this is no `Pointer`",
        ),
    )
}

fn no_array(check: &mut Walking<'_>, node: Node) -> Stop {
    check.state.error_found_by(
        Code::NoSuchField,
        "memory.md",
        at_node(node),
        Message::new("an index reaches an element of an array, and this is none"),
    )
}

fn index_erased(check: &mut Walking<'_>, node: Node) -> Stop {
    check.state.error_found_by(
        Code::NoSuchField,
        "memory.md",
        at_node(node),
        Message::new(
            "where nothing runs an index reads nothing: name the cell through its access, `content_at(cells, i)`",
        ),
    )
}

fn through_address(check: &mut Walking<'_>, node: Node) -> Stop {
    check.state.error_found_by(
        Code::NoSuchField,
        "memory.md",
        at_node(node),
        Message::new(
            "where nothing runs no path goes through an address: name what the cell holds through its access",
        ),
    )
}

/// Whether a part holds an index step outside the blocks in it: one that
/// may bind a value in no place to a cell of the statement around it.
/// O(the nodes of the part outside its blocks).
pub(crate) fn indexes(check: &Walking<'_>, part: Node) -> bool {
    let statement = check.state.statement();
    let mut work = vec![part];
    while let Some(at) = work.pop() {
        match statement.kind(at) {
            NodeKind::Index => return true,
            NodeKind::Block => {}
            NodeKind::Error
            | NodeKind::Definition
            | NodeKind::Declaration
            | NodeKind::External
            | NodeKind::Binding
            | NodeKind::Write
            | NodeKind::Path
            | NodeKind::Attributes
            | NodeKind::Attribute
            | NodeKind::Name
            | NodeKind::Literal
            | NodeKind::Hole
            | NodeKind::Sort
            | NodeKind::SelfValue
            | NodeKind::SelfType
            | NodeKind::Constructor
            | NodeKind::Marked
            | NodeKind::Operand
            | NodeKind::Call
            | NodeKind::Field
            | NodeKind::Dereference
            | NodeKind::Pointer
            | NodeKind::Break
            | NodeKind::ConstructorStep
            | NodeKind::Entry
            | NodeKind::Binders
            | NodeKind::Binder
            | NodeKind::Given
            | NodeKind::Variadic
            | NodeKind::Tuple
            | NodeKind::List
            | NodeKind::Array
            | NodeKind::Type
            | NodeKind::ConstructorDeclaration
            | NodeKind::Function
            | NodeKind::FunctionType
            | NodeKind::Lambda
            | NodeKind::Match
            | NodeKind::Branch
            | NodeKind::Loop
            | NodeKind::Product
            | NodeKind::Sum
            | NodeKind::Comparison
            | NodeKind::Alternatives
            | NodeKind::As => work.extend(statement.children(at)),
        }
    }
    false
}

/// Whether a binder, by its name as written, has a cell: whether a
/// path from it in its scope takes an address that is its own. The local
/// is the binder as it stands where it is bound.
pub(crate) fn has_cell(check: &mut Walking<'_>, name: Name, local: Local) -> Stopping<bool> {
    let paths = {
        let run = &mut check.below.state;
        let statement = run.statement();
        let uses = check
            .statement_walk
            .uses
            .get_or_insert_with(|| luminus_names::blocks::uses(statement));
        match uses.addressed.get(&name) {
            Some(paths) => paths.clone(),
            None => return Ok(false),
        }
    };
    // A binder where nothing runs, or a constant, has no cell.
    if !check.bound_where_counted(local) || check.is_constant(local) {
        return Ok(false);
    }
    let type_ = check.local_type(local);
    if check.class_of(type_)?.in_program != luminus_rules::Answer::Yes {
        return Ok(false);
    }
    for path in paths {
        if own_address(check, local, &path)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether a path from a local takes an address of the local: its fields
/// go through no `Pointer`, and an index is of an array, not of an
/// address of one. O(the fields of the path and of the records it
/// crosses).
fn own_address(
    check: &mut Walking<'_>,
    local: Local,
    path: &luminus_names::blocks::Addressing,
) -> Stopping<bool> {
    let mut type_ = check.local_type(local);
    let mut whole = Value::Local(local);
    for &field in &path.fields {
        if check.pointed(type_)?.is_some() {
            return Ok(false);
        }
        let written = check.state.statement().text(field);
        let Some((fields, signs)) = luminus_checker_report::printer::field_signs(check, type_)?
        else {
            return Ok(false);
        };
        let Some(position) = signs
            .iter()
            .position(|sign| sign.name.as_deref() == Some(written))
        else {
            return Ok(false);
        };
        let Some(mut telescope) = fields.telescope else {
            return Ok(false);
        };
        for before in 0..position as u32 {
            let value = check.field_of(whole, before)?;
            luminus_checker_asking::unify::give_fitted(check, &mut telescope, value)?;
        }
        type_ = check.parameter(&telescope)?;
        whole = check.field_of(whole, position as u32)?;
    }
    Ok(!(path.indexed && check.pointed(type_)?.is_some()))
}

/// The cells of the binders of the function or lambda whose body is the
/// block `block`, at its head. None where the block is no such body; the
/// names a row of a `match` binds get theirs where they are bound
/// (`rows.rs`, `name_places`).
pub(crate) fn body_binders(check: &mut Walking<'_>, block: Node) -> Vec<Name> {
    let statement = check.state.statement();
    let Some(parent) = crate::loops::parent_of(check, block) else {
        return Vec::new();
    };
    let names = match statement.kind(parent) {
        NodeKind::Function => match statement.expression(parent) {
            luminus_reduced::Expression::Function { binders, .. } => binders
                .filter_map(|binder| match statement.binder(binder) {
                    luminus_reduced::BinderForm::Binder { name, .. } => Some(name),
                    luminus_reduced::BinderForm::Given { .. }
                    | luminus_reduced::BinderForm::Variadic
                    | luminus_reduced::BinderForm::Error => None,
                })
                .collect(),
            luminus_reduced::Expression::Name(_)
            | luminus_reduced::Expression::Literal { .. }
            | luminus_reduced::Expression::Hole
            | luminus_reduced::Expression::Sort
            | luminus_reduced::Expression::SelfValue
            | luminus_reduced::Expression::SelfType
            | luminus_reduced::Expression::Constructor { .. }
            | luminus_reduced::Expression::Marked { .. }
            | luminus_reduced::Expression::Operand { .. }
            | luminus_reduced::Expression::TupleType { .. }
            | luminus_reduced::Expression::Tuple { .. }
            | luminus_reduced::Expression::List { .. }
            | luminus_reduced::Expression::Array { .. }
            | luminus_reduced::Expression::Block { .. }
            | luminus_reduced::Expression::Type { .. }
            | luminus_reduced::Expression::FunctionType { .. }
            | luminus_reduced::Expression::Lambda { .. }
            | luminus_reduced::Expression::Match { .. }
            | luminus_reduced::Expression::Loop { .. }
            | luminus_reduced::Expression::Operation { .. }
            | luminus_reduced::Expression::Error => Vec::new(),
        },
        NodeKind::Lambda => match statement.expression(parent) {
            luminus_reduced::Expression::Lambda { parameters, .. } => {
                let mut names = Vec::new();
                for entry in parameters {
                    names.extend(pattern_names(check, statement.entry(entry).value));
                }
                names
            }
            luminus_reduced::Expression::Name(_)
            | luminus_reduced::Expression::Literal { .. }
            | luminus_reduced::Expression::Hole
            | luminus_reduced::Expression::Sort
            | luminus_reduced::Expression::SelfValue
            | luminus_reduced::Expression::SelfType
            | luminus_reduced::Expression::Constructor { .. }
            | luminus_reduced::Expression::Marked { .. }
            | luminus_reduced::Expression::Operand { .. }
            | luminus_reduced::Expression::TupleType { .. }
            | luminus_reduced::Expression::Tuple { .. }
            | luminus_reduced::Expression::List { .. }
            | luminus_reduced::Expression::Array { .. }
            | luminus_reduced::Expression::Block { .. }
            | luminus_reduced::Expression::Type { .. }
            | luminus_reduced::Expression::Function { .. }
            | luminus_reduced::Expression::FunctionType { .. }
            | luminus_reduced::Expression::Match { .. }
            | luminus_reduced::Expression::Loop { .. }
            | luminus_reduced::Expression::Operation { .. }
            | luminus_reduced::Expression::Error => Vec::new(),
        },
        NodeKind::Error
        | NodeKind::Definition
        | NodeKind::Declaration
        | NodeKind::External
        | NodeKind::Binding
        | NodeKind::Write
        | NodeKind::Path
        | NodeKind::Attributes
        | NodeKind::Attribute
        | NodeKind::Name
        | NodeKind::Literal
        | NodeKind::Hole
        | NodeKind::Sort
        | NodeKind::SelfValue
        | NodeKind::SelfType
        | NodeKind::Constructor
        | NodeKind::Marked
        | NodeKind::Operand
        | NodeKind::Call
        | NodeKind::Field
        | NodeKind::Dereference
        | NodeKind::Pointer
        | NodeKind::Break
        | NodeKind::Index
        | NodeKind::ConstructorStep
        | NodeKind::Entry
        | NodeKind::Binders
        | NodeKind::Binder
        | NodeKind::Given
        | NodeKind::Variadic
        | NodeKind::Tuple
        | NodeKind::List
        | NodeKind::Array
        | NodeKind::Block
        | NodeKind::Type
        | NodeKind::ConstructorDeclaration
        | NodeKind::FunctionType
        | NodeKind::Match
        | NodeKind::Branch
        | NodeKind::Loop
        | NodeKind::Product
        | NodeKind::Sum
        | NodeKind::Comparison
        | NodeKind::Alternatives
        | NodeKind::As => Vec::new(),
    };
    let uses = check
        .statement_walk
        .uses
        .get_or_insert_with(|| luminus_names::blocks::uses(statement));
    names
        .into_iter()
        .filter(|name| uses.addressed.contains_key(name))
        .collect()
}

/// Gives a cell to each binder of `names` that has one, as it stands now
/// in scope, each a statement of the block in work.
pub(crate) fn binder_cells(check: &mut Walking<'_>, item: Node, names: &[Name]) -> Stopping<()> {
    for &name in names {
        let written = check.state.statement().text(name);
        let Some((Value::Local(local), _)) =
            luminus_checker_asking::heads::local_of(check, written)
        else {
            continue;
        };
        if crate::cells::cell_of(check, local).is_some() || !has_cell(check, name, local)? {
            continue;
        }
        crate::cells::bind(check, item, name, local)?;
    }
    Ok(())
}

/// The names a pattern binds, in order.
fn pattern_names(check: &Walking<'_>, pattern: Node) -> Vec<Name> {
    check.state.statement().bound_names(pattern)
}
