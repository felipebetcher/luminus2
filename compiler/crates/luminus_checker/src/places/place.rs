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
//!   leave (`operand::project`);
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
//! read first, bound in front; a cell of a some-type, as that of a field
//! whose type names a field before it, holds its value packed, and the
//! step reads through to the value (`read_cell`). This is how rustc's
//! `PlaceTy::projection_ty` (`rustc_middle`, `mir/tcx.rs`) carries the
//! type along a place: each step is typed from the type the step before
//! it reached, never from the declaration alone. So `vector.buffer[i]` reads the field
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

use crate::walk::root::Walking;
pub(crate) use luminus_abstract_syntax::Step;
use luminus_abstract_syntax::{FunctionWritten, Name, Node, PartWithEnds};
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_tokens::view::Tokens;
use luminus_checker_unification::operands::Operand;
use luminus_checker_unification::view::Asking;
use luminus_checker_unification::view::HoldsAsking;
use luminus_diagnostics::{Code, Message};
use luminus_names::role_table::Role;
use luminus_rules::CountReads;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ReadsCountKept;
use luminus_rules::TypingReads;
use luminus_rules::{Fresh, Local, Subject, Typed, Value};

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
enum Use {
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
pub(super) struct Named {
    /// What stands before the dot.
    pub(super) type_: Typed,
    pub(super) name: Name,
    pub(super) rest: Vec<(Step, Subject)>,
}

/// What the walk of a place reaches: where it stands, or a field step
/// after what stands for a type.
enum Reached {
    At(At),
    Named(Named),
}

/// What an operand reads of a place: its value or its address, or the
/// first field step of it after what stands for a type.
pub(super) enum Read {
    Typed(Typed),
    Named(Named),
}

/// The value a place holds, where a value is expected, or the first field
/// step of it after what stands for a type.
pub(super) fn read_or_named(check: &mut Walking<'_>, node: Node, place: Place) -> Stopping<Read> {
    match reach(check, node, place, Use::Read, true)? {
        Reached::At(at) => read_at(check, node, at).map(Read::Typed),
        Reached::Named(named) => Ok(Read::Named(named)),
    }
}

/// The address of a place, or the first field step of it after what
/// stands for a type.
pub(super) fn address_or_named(
    check: &mut Walking<'_>,
    node: Node,
    place: Place,
) -> Stopping<Read> {
    match reach(check, node, place, Use::Address, true)? {
        Reached::At(at) => address_at(check, node, at).map(Read::Typed),
        Reached::Named(named) => Ok(Read::Named(named)),
    }
}

/// The rest of a path read from a value whose type waited
/// (`steps.rs`, `Step::Path`), taken up once it is known.
pub(crate) fn read_from_value(
    check: &mut Walking<'_>,
    node: Node,
    value: Typed,
    rest: Vec<Step>,
) -> Stopping<Typed> {
    // The first step is the `.dereference` that waited, at a value walked
    // and named where it stood: it goes through the address, as `taken`
    // does, and the steps after it are walked from the cell.
    let mut rest = rest.into_iter();
    let first = rest.next().ok_or(luminus_rules::Wrong::malformed())?;
    match first {
        Step::Dereference => {}
        Step::Field(_) | Step::Index(_) => return Err(luminus_rules::Wrong::malformed().into()),
    }
    if !holds_address(&mut check.checker.rules, value.type_())? {
        return Err(no_pointer(&mut check.checker, node));
    }
    let erased = check.checker.rules.count_kept().position_here().erased();
    if erased {
        return Err(through_address(&mut check.checker, node));
    }
    let mut steps = Vec::new();
    for step in rest {
        steps.push((step, check.checker.rules.counting().subject()));
    }
    let at = At::Cell(value);
    match walked_from(
        check,
        node,
        at,
        steps.into_iter(),
        (Use::Read, false, erased),
    )? {
        Reached::At(at) => read_at(check, node, at),
        Reached::Named(_) => Err(luminus_rules::Wrong::malformed().into()),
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
    let function = crate::places::cells::walked(check, node, role)?;
    let value = check.typing().value(&value)?;
    let item = luminus_checker_tokens::moves::value_operand(&mut check.tokens(), node, value)?;
    crate::calls::written::call_written(check, node, function, vec![(Some("item"), item)])
}

/// The address where a walk stands, `.pointer` (LUS2038 where it is no
/// place).
fn address_at(check: &mut Walking<'_>, node: Node, at: At) -> Stopping<Typed> {
    match at {
        At::Cell(at) | At::Packed(at) => Ok(at),
        At::Element(at, index, data) => element_address(check, node, at, index, data),
        At::Constant { name, fields, .. } => constant_cell(check, node, name, &fields),
        At::Value(_) => Err(no_place(&mut check.checker, node)),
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
        && crate::places::cells::cell_of(&check.cells, local).is_none()
        && let Some(fields) = fields_held(&mut check.tokens(), local, &place.steps)?
    {
        return crate::places::records::path_written(check, item, local, &fields, value);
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
// tidy(forces_wait decided_for_the_block): where a write through a path of a local reaches, read
// where the write's statement ends (`language/syntax.md`, Unification; Blocks, Writes)
fn fields_held(
    check: &mut luminus_checker_tokens::view::Tokens<'_, '_>,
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
    // Fields that cross no `Pointer` are the local's own, which the write
    // decides for the rest of the block.
    let own = luminus_checker_tokens::waits::stages::decided_for_the_block(check, |check| {
        own_address(&mut check.asking(), local, &path)
    })?;
    Ok(own.then_some(fields))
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
    let erased = check.checker.rules.count_kept().position_here().erased();
    let mut steps = place.steps.into_iter().peekable();
    let at = match place.root {
        Root::Value(value) => At::Value(value),
        Root::Constant { value, name } => At::Constant {
            value,
            name,
            fields: Vec::new(),
        },
        Root::Local(local) => match crate::places::cells::cell_of(&check.cells, local) {
            // Where nothing runs the local is what its access holds.
            Some(cell) if erased && used != Use::Address => {
                At::Value(crate::places::cells::read(check, node, local, cell)?)
            }
            Some(_) => At::Cell(check.typing().variable(Fresh::NEW, local)?),
            None => {
                // A field written of a local with no cell is the value
                // written (`records.rs`).
                if let Some(name) = steps.peek().and_then(|(step, _)| step.field())
                    && crate::places::records::any_written(check, local)
                    && let Some(number) =
                        crate::places::records::field_number(&mut check.checker, local, name)?
                {
                    steps.next();
                    At::Value(
                        match crate::places::records::field_read(check, local, number) {
                            Some(held) => check.typing().variable(Fresh::NEW, held)?,
                            None => {
                                let whole = check.typing().variable(Fresh::NEW, local)?;
                                let whole = luminus_checker_tokens::call::checked::inferred_here(
                                    &mut check.tokens().checker.rules,
                                    whole,
                                )?;
                                let subject = check.checker.rules.counting().subject();
                                check
                                    .typing()
                                    .projection(Fresh::NEW, whole, &subject, number)?
                            }
                        },
                    )
                } else {
                    At::Value(check.typing().variable(Fresh::NEW, local)?)
                }
            }
        },
    };
    walked_from(check, node, at, steps, (used, named, erased))
}

/// The steps of a place walked from where the walk stands (`reach`).
fn walked_from(
    check: &mut Walking<'_>,
    node: Node,
    mut at: At,
    mut steps: impl Iterator<Item = (Step, Subject)>,
    (used, named, erased): (Use, bool, bool),
) -> Stopping<Reached> {
    while let Some((step, subject)) = steps.next() {
        if named
            && let Some(name) = step.field()
            && let At::Value(value) | At::Constant { value, .. } = &at
            && crate::places::operand::stands_for_a_type(&mut check.asking(), value)?
        {
            let (At::Value(value) | At::Constant { value, .. }) = at else {
                return Err(luminus_rules::Wrong::malformed().into());
            };
            let (type_, _) =
                crate::front::bound_in_front::named_in_front(check, node, subject.began(), value)?;
            return Ok(Reached::Named(Named {
                type_,
                name,
                rest: steps.collect(),
            }));
        }
        // `.dereference` reads the type of the value, which must be an
        // address: where it waits, the read of the rest of the path waits
        // for it, kept with the value and the steps from there
        // (`language/syntax.md`, Unification). A field waits so in
        // `project`.
        let dereference = match step {
            Step::Dereference => true,
            Step::Field(_) | Step::Index(_) => false,
        };
        if dereference
            && used == Use::Read
            && let At::Value(value) = &at
            && let Some(on) = check.checker.rules.converting().waits_on(value.type_())?
        {
            let At::Value(value) = at else {
                return Err(luminus_rules::Wrong::malformed().into());
            };
            // Named where it was walked, as `taken` reads it, so that it
            // is read by that name where the walk is taken up. The
            // subjects of the steps are asked again there, in their turn;
            // these are not taken.
            let (value, _) =
                crate::front::bound_in_front::named_in_front(check, node, subject.began(), value)?;
            let rest = std::iter::once(step)
                .chain(steps.map(|(step, _)| step))
                .collect();
            let kept = crate::walk::steps::Step::Path { node, value, rest };
            let read = crate::walk::steps::postpone(check, kept, None, on, at_node(node))?;
            return Ok(Reached::At(At::Value(read)));
        }
        at = taken(check, node, at, step, subject, used, erased)?;
    }
    Ok(Reached::At(at))
}

/// Whether a value of a type holds an address, which a step goes through.
/// A type not known yet holds none here: the step is a projection, which
/// waits on the type where it reads its field.
// tidy(waits stop_waits): a value whose type is not known yet holds no address here: its step is a
// projection, which waits on the type where it reads its field
fn holds_address(rules: &mut luminus_rules::Check<'_>, type_: Value) -> Stopping<bool> {
    match rules.typing().pointed(type_).map_err(Stop::from) {
        Ok(pointed) => Ok(pointed.is_some()),
        Err(Stop::Waits(_)) => Ok(false),
        Err(stop) => Err(stop),
    }
}

/// One step of the walk.
// tidy(forces_wait decided_for_the_block): whether a value indexed in no place has a cell, an
// array's, read where its statement ends (`language/syntax.md`, Unification; `memory.md`, Paths)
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
                let value =
                    crate::front::bound_in_front::named(check, node, subject.began(), value)?;
                if holds_address(&mut check.checker.rules, value.type_())? {
                    // A constant that holds an address is the address.
                    at = At::Value(value);
                    continue;
                }
                return match step {
                    Step::Field(field) => {
                        let value = crate::places::operand::project(check, value, subject, field)?;
                        fields.push(field);
                        Ok(At::Constant {
                            value,
                            name,
                            fields,
                        })
                    }
                    Step::Index(index) => {
                        let array = luminus_checker_tokens::waits::stages::decided_for_the_block(
                            check,
                            |check| {
                                luminus_checker_unification::library::array_type(
                                    &mut check.asking().checker.rules,
                                    value.type_(),
                                )
                            },
                        )?;
                        if array.is_none() {
                            return Err(no_array(&mut check.checker, node));
                        }
                        if erased && used != Use::Address {
                            return Err(index_erased(&mut check.checker, node));
                        }
                        let array = constant_cell(check, node, name, &fields)?;
                        Ok(At::Element(array, index, Data::ReadOnly))
                    }
                    Step::Dereference => Err(no_pointer(&mut check.checker, node)),
                };
            }
            At::Value(value) => {
                // A value bound in front, as a call that is no term at the
                // head of a path, is read by its name: a field of it is a
                // use of that field alone, and its other fields stay in
                // scope (`language/syntax.md`, Blocks).
                let (value, in_front) = crate::front::bound_in_front::named_in_front(
                    check,
                    node,
                    subject.began(),
                    value,
                )?;
                if in_front {
                    subject = check.checker.rules.counting().subject();
                }
                if holds_address(&mut check.checker.rules, value.type_())? {
                    // A step at an address goes through it. Where nothing
                    // runs only a field with no cell is read through it:
                    // it is a projection of the content, never a load
                    // (`language/memory.md`, A record in a cell).
                    if erased && used != Use::Address {
                        let Some(name) = step.field() else {
                            return Err(through_address(&mut check.checker, node));
                        };
                        match crate::places::cells::field(check, node, value, name)? {
                            crate::places::cells::Field::Content(position, address)
                                if used == Use::Read =>
                            {
                                return Ok(At::Value(crate::places::cells::content_field(
                                    check, node, address, position,
                                )?));
                            }
                            crate::places::cells::Field::Content(_, address)
                            | crate::places::cells::Field::Cell(address) => {
                                check.typing().given_up(address);
                                return Err(through_address(&mut check.checker, node));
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
                    Step::Field(name) => Ok(At::Value(crate::places::operand::project(
                        check, value, subject, name,
                    )?)),
                    Step::Index(index) => {
                        let array = luminus_checker_tokens::waits::stages::decided_for_the_block(
                            check,
                            |check| {
                                luminus_checker_unification::library::array_type(
                                    &mut check.asking().checker.rules,
                                    value.type_(),
                                )
                            },
                        )?;
                        if array.is_none() {
                            return Err(no_array(&mut check.checker, node));
                        }
                        if erased {
                            return Err(index_erased(&mut check.checker, node));
                        }
                        let cell = crate::places::cells::bind_for_statement(check, node, value)?;
                        Ok(At::Element(cell, index, Data::Written))
                    }
                    Step::Dereference => Err(no_pointer(&mut check.checker, node)),
                };
            }
            At::Cell(address) => {
                let Some(held) = check.typing().pointed(address.type_())? else {
                    return Err(luminus_rules::Wrong::malformed().into());
                };
                // A cell of a some-type holds its value packed, and a path
                // goes through to the value (`language/syntax.md`, Some
                // value of a type): the cell of a field whose type names a
                // field before it, as `buffer` of an `ArrayList`.
                let value = check.typing().some_value(held)?.unwrap_or(held);
                if check.typing().pointed(value)?.is_some() {
                    // The cell holds an address: it is read, and the
                    // step goes through what it holds.
                    if erased {
                        return Err(through_address(&mut check.checker, node));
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
                        match crate::places::cells::field(check, node, address, name)? {
                            // A field of a packed record is at alignment 1.
                            crate::places::cells::Field::Cell(at)
                                if check.typing().unaligned_of(held)?.is_some() =>
                            {
                                Ok(At::Packed(at))
                            }
                            crate::places::cells::Field::Cell(at) => Ok(At::Cell(at)),
                            // An erased or `tracked` field is read off the
                            // content; it has no cell to address or write.
                            crate::places::cells::Field::Content(position, address)
                                if used == Use::Read =>
                            {
                                Ok(At::Value(crate::places::cells::content_field(
                                    check, node, address, position,
                                )?))
                            }
                            crate::places::cells::Field::Content(..) => {
                                Err(no_cell(&mut check.checker, node))
                            }
                        }
                    }
                    Step::Index(index) => {
                        if luminus_checker_unification::library::array_type(
                            &mut check.asking().checker.rules,
                            held,
                        )?
                        .is_none()
                        {
                            return Err(no_array(&mut check.checker, node));
                        }
                        if erased && used != Use::Address {
                            return Err(index_erased(&mut check.checker, node));
                        }
                        Ok(At::Element(address, index, Data::Written))
                    }
                    Step::Dereference => Err(no_pointer(&mut check.checker, node)),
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
    let erased = check.checker.rules.count_kept().position_here().erased();
    if used == Use::Read && !erased {
        let held = element_type(check.checker(), node, &array)?;
        if copied(&mut check.checker.rules, held)? {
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
    let mut address = crate::operators::literals::constant_address(check, node, name)?;
    for &field in fields {
        address = crate::places::cells::field_address(check, node, address, field)?;
    }
    Ok(address)
}

/// The type an element of the array at an address holds.
fn element_type(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    node: Node,
    array: &Typed,
) -> Stopping<Value> {
    let Some(held) = check.typing().pointed(array.type_())? else {
        return Err(no_array(check, node));
    };
    match luminus_checker_unification::library::array_type(&mut check.rules, held)? {
        Some(element) => Ok(element.held),
        None => Err(no_array(check, node)),
    }
}

/// A read takes apart what it read where it stands, so the content of the
/// access at its address is read there (`heads::content_value`).
fn read_where_it_stands(check: &mut Tokens<'_, '_>, node: Node, address: &Typed) -> Stopping<()> {
    let address = check.typing().value(address)?;
    if let Some(content) = luminus_checker_tokens::search::address::held_at(check, node, address)? {
        luminus_checker_unification::heads::content_value(
            &mut check.asking(),
            luminus_checker_unification::shapes::Stands::WhereTheStepStands,
            content,
        )?;
    }
    Ok(())
}

/// Whether a value of a type is copied: of class `free`.
fn copied(check: &mut luminus_rules::Check<'_>, type_: Value) -> Stopping<bool> {
    let class = check.converting().class_of(type_)?;
    Ok(class.in_program == luminus_rules::Answer::Yes
        && class.used_once == luminus_rules::Answer::No)
}

/// A read of the cell at an address: `read` or `move_out` by the class of
/// what it holds, bound in front, its equation taken apart, so that the
/// value read is the content (`cells.rs`, `read_at`). A cell of a
/// some-type is read packed, and the path goes through to its value.
pub(super) fn read_cell(check: &mut Walking<'_>, node: Node, at: Typed) -> Stopping<Typed> {
    read_where_it_stands(&mut check.tokens(), node, &at)?;
    let some = match check.typing().pointed(at.type_())? {
        Some(held) => luminus_checker_tokens::moves::mend::pieces::fields(check.checker(), held)?,
        None => None,
    };
    let began = check.checker.rules.counting().began();
    let value = check.typing().value(&at)?;
    let at = luminus_checker_tokens::moves::value_operand(&mut check.tokens(), node, value)?;
    let mut typed = crate::places::cells::read_at(check, node, began, at)?;
    if let Some(count) = some {
        let whole = luminus_checker_tokens::call::checked::inferred_here(
            &mut check.tokens().checker.rules,
            typed,
        )?;
        let through = check.checker.rules.counting().subject();
        typed = check
            .typing()
            .projection(Fresh::NEW, whole, &through, count as u32 - 1)?;
    }
    Ok(typed)
}

/// `read_at` or `move_out_at` of an element by the class of what it
/// holds, bound in front, which gives the element.
fn element_read(check: &mut Walking<'_>, node: Node, array: Typed, index: Node) -> Stopping<Typed> {
    read_where_it_stands(&mut check.tokens(), node, &array)?;
    let held = element_type(check.checker(), node, &array)?;
    let name = if copied(&mut check.checker.rules, held)? {
        Role::ReadAt
    } else {
        Role::MoveOutAt
    };
    let began = check.checker.rules.counting().began();
    let depth = check.checker.scope.entries().len();
    let made = luminus_checker_state::checker::unknowns(&mut check.checker).made();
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
/// scope stood at `depth` is frozen again after it (`refreezing.rs`,
/// `frozen_in_front`). The one end of every read, of a cell and of an
/// element.
// tidy(forces_wait statement_ends): a read is bound in front, a statement of its own
// (`language/syntax.md`, Blocks)
pub(super) fn known_read(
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
        ..luminus_checker_state::checker::unknowns(&mut check.checker).made())
        .map(|index| {
            luminus_checker_state::checker::unknowns(&mut check.checker)
                .at(index)
                .unknown
        })
        .collect();
    let at = luminus_checker_tokens::waits::stages::Boundary::statement_ends();
    luminus_checker_tokens::waits::stages::press(&mut check.tokens(), at, &left_open)?;
    // `same` is an `Equal`, of one constructor.
    let only = luminus_rules::terms::ConstructorNumber::ONLY;
    luminus_checker_tokens::in_front::taken_apart(&mut check.tokens(), node, same, only)?;
    crate::front::refreezing::frozen_in_front(check, node, depth)?;
    Ok(check.typing().variable(Fresh::NEW, value)?)
}

/// The address of an element: `index`, bound in front, where code runs,
/// which owes the bound; `at_cell(at, natural(i))` where nothing does.
/// In read-only static data, an element at a closed index has an address
/// the checker computes, `at_cell`, a value form, bound in front as a
/// constant where code runs (`language/values.md`, The address of a
/// constant).
// tidy(decides typing_computed): the address of a cell of an array where code runs, bound in front
// as a constant
fn element_address(
    check: &mut Walking<'_>,
    node: Node,
    array: Typed,
    index: Node,
    data: Data,
) -> Stopping<Typed> {
    let erased = check.checker.rules.count_kept().position_here().erased();
    if !erased && data == Data::Written {
        let began = check.checker.rules.counting().began();
        let call = element_call(check, node, Role::IndexOf, array, Operand::Node(index))?;
        return in_front(check, node, began, call, 2);
    }
    pointer(&mut check.asking(), node, &array)?;
    let type_ = index_type(check, node, &array)?;
    let walked = luminus_rules::Typing::part_apart(check, |check| {
        let type_ = check.checker.rules.writing().written_typed(type_)?;
        let expected = check.typing().as_expected(&type_)?;
        crate::walk::entries::check_against(check, index, expected)
    })?;
    let index = Operand::Walked {
        node: index,
        part: walked,
    };
    if erased {
        let array = operand(&mut check.tokens(), node, &array)?;
        return at_cell(check, node, array, index);
    }
    if !closed(&mut check.asking(), &index)? {
        let began = check.checker.rules.counting().began();
        let call = element_call(check, node, Role::IndexOf, array, index)?;
        return in_front(check, node, began, call, 2);
    }
    let runs = crate::front::bound_in_front::constant_in_front(&mut check.tokens());
    let array = operand(&mut check.tokens(), node, &array)?;
    if !runs {
        return at_cell(check, node, array, index);
    }
    let began = check.checker.rules.counting().began();
    let typed = luminus_rules::Typing::computed(check, |check| at_cell(check, node, array, index))?;
    Ok(
        match crate::front::bound_in_front::constant(check, node, began, typed)? {
            Ok(name) | Err(name) => name,
        },
    )
}

/// Whether a walked index is a number the checker knows.
fn closed(check: &mut Asking<'_, '_>, index: &Operand) -> Stopping<bool> {
    let Operand::Walked { part, .. } = index else {
        return Ok(false);
    };
    let value = check.typing().value(part)?;
    luminus_checker_unification::shapes::literal(
        check,
        luminus_checker_unification::shapes::Stands::WhereTheStepStands,
        value,
    )
}

/// `at_cell(at, natural(i))`, the address of an element in a type.
fn at_cell(check: &mut Walking<'_>, node: Node, array: Operand, index: Operand) -> Stopping<Typed> {
    let at_cell = crate::places::cells::role(check.checker(), node, Role::AtCell)?;
    let natural = crate::places::cells::role(check.checker(), node, Role::NaturalOf)?;
    let at_cell = luminus_checker_unification::library::mentioned(check.asking().checker, at_cell)?;
    let number = luminus_rules::Typing::part_apart(check, |check| {
        let natural =
            luminus_checker_unification::library::mentioned(check.asking().checker, natural)?;
        crate::calls::written::call_written(check, node, natural, vec![(Some("x"), index)])
    })?;
    crate::calls::written::call_written(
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
    let index = crate::places::cells::walked(check, node, Role::IndexOf)?;
    let Some(held) = check.typing().pointed(array.type_())? else {
        return Err(no_array(&mut check.checker, node));
    };
    let Some(of) =
        luminus_checker_unification::library::array_type(&mut check.asking().checker.rules, held)?
    else {
        return Err(no_array(&mut check.checker, node));
    };
    let at = check.typing().value(array)?;
    let mut telescope = check.checker.rules.converting().telescope(index.type_())?;
    for given in [of.held, of.length, at] {
        luminus_checker_unification::unify::give_fitted(
            &mut check.asking(),
            &mut telescope,
            given,
        )?;
    }
    Ok(check.checker.rules.converting().parameter(&telescope)?)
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
    pointer(&mut check.asking(), item, &array)?;
    // A start is written in the cell of the element, as any cell is
    // started (`starts.rs`).
    if crate::places::starts::is_start(check.checker.here.statement(), value) {
        let at = element_address(check, item, array, index, Data::Written)?;
        return write_cell(check, item, at, value, false);
    }
    let write = crate::places::cells::role(check.checker(), item, Role::WriteAt)?;
    let held = element_type(check.checker(), item, &array)?;
    let array = check.typing().value(&array)?;
    crate::places::cells::written_statement(check, item, move |check| {
        let write = luminus_checker_unification::library::mentioned(check.asking().checker, write)?;
        let at = luminus_checker_tokens::moves::value_operand(&mut check.tokens(), item, array)?;
        let value = held_at(check, value, held)?;
        crate::calls::written::call_written(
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
pub(super) fn write_cell(
    check: &mut Walking<'_>,
    item: Node,
    at: Typed,
    value: Node,
    packed: bool,
) -> Stopping<()> {
    pointer(&mut check.asking(), item, &at)?;
    // A write with an entry `.Uninitialized` starts its constructor.
    if !packed && crate::places::starts::started(check, item, &at, value)? {
        check.typing().given_up(at);
        return Ok(());
    }
    let write = crate::places::cells::role(check.checker(), item, Role::Write)?;
    let Some(held) = check.typing().pointed(at.type_())? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let at = check.typing().value(&at)?;
    crate::places::cells::written_statement(check, item, move |check| {
        let write = luminus_checker_unification::library::mentioned(check.asking().checker, write)?;
        let at = luminus_checker_tokens::moves::value_operand(&mut check.tokens(), item, at)?;
        let value = match packed {
            false => held_at(check, value, held)?,
            true => {
                let part = luminus_rules::Typing::part_apart(check, |check| {
                    let pack = crate::places::cells::walked(check, value, Role::Pack)?;
                    let typed = crate::calls::written::call_written(
                        check,
                        value,
                        pack,
                        vec![(Some("item"), Operand::Node(value))],
                    )?;
                    let type_ = check.checker.rules.writing().written_typed(held)?;
                    let expected = check.typing().as_expected(&type_)?;
                    luminus_checker_tokens::call::checked::checked(
                        &mut check.tokens(),
                        value,
                        typed,
                        expected,
                    )
                })?;
                Operand::Walked { node: value, part }
            }
        };
        crate::calls::written::call_written(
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
        let type_ = check.checker.rules.writing().written_typed(held)?;
        let expected = check.typing().as_expected(&type_)?;
        crate::walk::entries::check_against(check, value, expected)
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
    pointer(&mut check.asking(), node, &array)?;
    let function = crate::places::cells::walked(check, node, name)?;
    let array = operand(&mut check.tokens(), node, &array)?;
    crate::calls::written::call_written(
        check,
        node,
        function,
        vec![(Some("at"), array), (Some("i"), index)],
    )
}

/// An address as an operand of a call the checker writes.
fn operand(check: &mut Tokens<'_, '_>, node: Node, at: &Typed) -> Stopping<Operand> {
    let value = check.typing().value(at)?;
    luminus_checker_tokens::moves::value_operand(check, node, value)
}

/// That a part is an address (`addresses::is_address_type`).
fn pointer(check: &mut Asking<'_, '_>, node: Node, at: &Typed) -> Stopping<()> {
    if luminus_checker_unification::addresses::is_address_type(check, at.type_())? {
        Ok(())
    } else {
        Err(no_array(check.checker, node))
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
    Ok(check.typing().variable(Fresh::NEW, value)?)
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
    let Some(bindings) =
        luminus_checker_tokens::in_front::opened(&mut check.tokens(), node, began, call, count)?
    else {
        return Err(crate::front::bound_in_front::no_statement_takes(
            check.checker(),
            node,
            "a part that takes an access where no statement stands in front",
            "memory.md#access",
        ));
    };
    Ok(bindings)
}

fn no_place(check: &mut Checker<'_>, node: Node) -> Stop {
    check.error(
        Code::NotAPlace,
        at_node(node),
        Message::new(
            "`.pointer` names the address of a place, and this value has none: keep the value in a variable first",
        ),
    )
}

fn no_cell(check: &mut Checker<'_>, node: Node) -> Stop {
    check.error(
        Code::NotAPlace,
        at_node(node),
        Message::new("an erased or `tracked` field has no cell, and so no address"),
    )
}

fn no_pointer(check: &mut Checker<'_>, node: Node) -> Stop {
    check.error_found_by(
        Code::NoSuchField,
        "memory.md",
        at_node(node),
        Message::new(
            "`.dereference` names the cell an address points to, and this is no `Pointer`",
        ),
    )
}

fn no_array(check: &mut Checker<'_>, node: Node) -> Stop {
    check.error_found_by(
        Code::NoSuchField,
        "memory.md",
        at_node(node),
        Message::new("an index reaches an element of an array, and this is none"),
    )
}

fn index_erased(check: &mut Checker<'_>, node: Node) -> Stop {
    check.error_found_by(
        Code::NoSuchField,
        "memory.md",
        at_node(node),
        Message::new(
            "where nothing runs an index reads nothing: name the cell through its access, `content_at(cells, i)`",
        ),
    )
}

fn through_address(check: &mut Checker<'_>, node: Node) -> Stop {
    check.error_found_by(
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
// tidy(ends): the syntax of the part, a tree
pub(crate) fn indexes(here: &luminus_checker_state::here::StatementInWork<'_>, part: Node) -> bool {
    let statement = here.statement();
    let mut work = vec![part];
    while let Some(at) = work.pop() {
        match statement.postfix(at).step() {
            Some(Step::Index(_)) => return true,
            Some(Step::Field(_) | Step::Dereference) | None => {}
        }
        match statement.expression(at).part_with_ends() {
            // A block holds its own.
            Some(PartWithEnds::Block { .. }) => {}
            Some(PartWithEnds::Match { .. } | PartWithEnds::Loop { .. }) | None => {
                work.extend(statement.children(at));
            }
        }
    }
    false
}

/// Whether a binder, by its name as written, has a cell: whether a
/// path from it in its scope takes an address that is its own. The local
/// is the binder as it stands where it is bound.
// tidy(forces_wait decided_for_the_block): whether a local has a cell, read where the statement
// that binds it ends (`language/syntax.md`, Unification; `memory.md`, A local with an address)
pub(crate) fn has_cell(check: &mut Walking<'_>, name: Name, local: Local) -> Stopping<bool> {
    luminus_checker_tokens::waits::stages::decided_for_the_block(check, |check| {
        cell_read(check, name, local)
    })
}

/// Whether a binder has a cell, read as its type stands now (`has_cell`).
fn cell_read(check: &mut Walking<'_>, name: Name, local: Local) -> Stopping<bool> {
    let paths = {
        let statement = check.checker.here.statement();
        let uses = check
            .statement_walk
            .uses(|| luminus_names::blocks::uses(statement));
        match uses.addressed.get(&name) {
            Some(paths) => paths.clone(),
            None => return Ok(false),
        }
    };
    // A binder where nothing runs, or a constant, has no cell.
    if !check.checker.rules.counting().bound_where_counted(local)
        || check.checker.rules.is_constant(local)
    {
        return Ok(false);
    }
    let type_ = check.checker.rules.local_type(local);
    if check.checker.rules.converting().class_of(type_)?.in_program != luminus_rules::Answer::Yes {
        return Ok(false);
    }
    for path in paths {
        if own_address(&mut check.asking(), local, &path)? {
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
    check: &mut Asking<'_, '_>,
    local: Local,
    path: &luminus_names::blocks::Addressing,
) -> Stopping<bool> {
    let mut type_ = check.checker.rules.local_type(local);
    let mut whole = Value::local(local);
    for &field in &path.fields {
        if check.typing().pointed(type_)?.is_some() {
            return Ok(false);
        }
        let written = check.checker.here.statement().text(field);
        let Some((fields, signs)) =
            luminus_checker_report::printer::field_signs(check.checker, type_)?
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
            let value = check.typing().field_of(whole, before)?;
            luminus_checker_unification::unify::give_fitted(check, &mut telescope, value)?;
        }
        type_ = check.checker.rules.converting().parameter(&telescope)?;
        whole = check.typing().field_of(whole, position as u32)?;
    }
    Ok(!(path.indexed && check.typing().pointed(type_)?.is_some()))
}

/// The cells of the binders of the function or lambda whose body is the
/// block `block`, at its head. None where the block is no such body; the
/// names a row of a `match` binds get theirs where they are bound
/// (`sides.rs`, `name_places`).
pub(crate) fn body_binders(check: &mut Walking<'_>, block: Node) -> Vec<Name> {
    let statement = check.checker.here.statement();
    let Some(parent) = crate::loops::in_work::parent_of(check, block) else {
        return Vec::new();
    };
    let names = match statement.expression(parent).function() {
        Some(FunctionWritten::Function { binders, .. }) => binders
            .filter_map(|binder| statement.binder(binder).bound().map(|(name, _)| name))
            .collect(),
        Some(FunctionWritten::Lambda { parameters, .. }) => {
            let mut names = Vec::new();
            for entry in parameters {
                names.extend(pattern_names(
                    &check.checker.here,
                    statement.entry(entry).value,
                ));
            }
            names
        }
        Some(FunctionWritten::Type { .. }) | None => Vec::new(),
    };
    let uses = check
        .statement_walk
        .uses(|| luminus_names::blocks::uses(statement));
    names
        .into_iter()
        .filter(|name| uses.addressed.contains_key(name))
        .collect()
}

/// Gives a cell to each binder of `names` that has one, as it stands now
/// in scope, each a statement of the block in work.
pub(crate) fn binder_cells(check: &mut Walking<'_>, item: Node, names: &[Name]) -> Stopping<()> {
    for &name in names {
        let written = check.checker.here.statement().text(name);
        let Some((local, _)) =
            luminus_checker_unification::heads::local_of(&check.checker.scope, written)
        else {
            continue;
        };
        if crate::places::cells::cell_of(&check.cells, local).is_some()
            || !has_cell(check, name, local)?
        {
            continue;
        }
        crate::places::cells::bind(check, item, name, local)?;
    }
    Ok(())
}

/// The names a pattern binds, in order.
fn pattern_names(
    here: &luminus_checker_state::here::StatementInWork<'_>,
    pattern: Node,
) -> Vec<Name> {
    here.statement().bound_names(pattern)
}
