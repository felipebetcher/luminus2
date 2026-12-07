//! `rep(T, value)`: a value seen through the layout of its type
//! (`language/memory.md`, Layout; the prelude, `rep`).
//!
//! **The rule.** `rep` is a declared function the block states
//! (`Known::Rep`, with `layout` beside it), and a call of it is read by
//! these rules where a rule that compares opens it (`equation.rs`,
//! `called_value`), as `layout` is. It reads `layout(T)`:
//!
//! - an integer is `fixed_integer_bytes(x)`, an address
//!   `address_rep(at)` and the cells of an array `rep_cells(cells)`,
//!   whatever the value: each a definition of the library stated
//!   `RepWord`, which the block in work states it read
//!   (`Check::stated_mention`), since the two of `bytes.lus` are of a module the
//!   prelude cannot name. What a word gives is compared with the type
//!   `rep` states before it is given, so a word of another type is no
//!   answer;
//! - a `Byte` is the list of itself;
//! - a record is the tuple `(head, tail)` of `rep` of each field with
//!   bytes, in the order of the links of its layout, `Unit` at the end;
//!   an erased field gives nothing. Its fields are read by projection, or
//!   off the constructor the value is;
//! - a type of several constructors, where the value is one of them, is
//!   `.Error` once for each constructor before it, then `.Ok` of its
//!   record, the last one's record alone;
//! - a value of `Unaligned(T)` is `rep` of its `unpack` at `T`, the bytes
//!   it has at its type, with `unpack` the member the block in work states
//!   it read (`Stating::Packing`).
//!
//! It is stuck where the layout is, at a float, at code,
//! where the value of a type of several constructors is no constructor,
//! and where the block states no word it needs.
//!
//! Time: O(the links of the layout read), each field a call of `rep`
//! that waits until it is opened, once for each shape of the call while
//! what it read holds (`equation.rs`, One answer for each shape): a call
//! opened again under each projection of a chain is computed once, and
//! `layout(T)` with it. Space: a value for each link.
//!
//! tidy(as_it_stands): a step of a comparison or of a decider's reading: an unknown it meets is
//! noted (`Readings::met`), and the one maker of "apart" or of a refutation answers blocked where its
//! reading met one (`different_after`, `Failure::refuted`)

use crate::layout_node::{layout_node, scalar_kind};
use luminus_rules_block_in_work::layer::ReadsWork;
use luminus_rules_conversion::rules_only::AddressesForRules;
use luminus_rules_conversion::rules_only::ConstructorsForRules;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_conversion::rules_only::WorkForRules;
use luminus_terms::{ConstructorNumber, Known, RepWord, Stating, Table};
use luminus_values::enumerations::{ListForm, ResultSide};

use crate::layout_node::{LayoutNode, ScalarKind};
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::layer::Aside;
use luminus_rules_conversion::layer::Converting;
use luminus_values::value::{Arguments, Elimination, Mention, RigidNode, Value};

/// A former with the values it is given.
type Applied = Option<(RigidNode, Vec<Value>)>;

/// The fields of a constructor a value is, with its number.
type ConstructedFields = Option<(Fields, ConstructorNumber)>;

/// Where the fields of a record are read from.
#[derive(Clone, Copy)]
enum Fields {
    /// By projection of the value.
    Projected(Value),
    /// The arguments of a constructor after its parameters: its fields.
    Given {
        constructor: Mention,
        fields: Arguments,
    },
}

/// A call of `rep` at a type and a value, computed; none where it is
/// stuck.
///
/// # Errors
///
/// At the bound of the check, and for a value no typed term has.
pub(crate) fn rep_call(
    check: &mut Converting<'_, '_>,
    member: RigidNode,
    runs: &[Arguments],
) -> Result<Option<Value>, Wrong> {
    let mut given = Vec::with_capacity(2);
    for run in runs {
        for position in 0..run.count() {
            given.push(
                check
                    .state()
                    .region()
                    .argument(*run, position)
                    .ok_or(Wrong::malformed())?,
            );
        }
    }
    let [type_, value] = given[..] else {
        return Ok(None);
    };
    let (writer, machine) = check.work_and_state();
    let rep = machine.member_at(writer, RigidNode::new(member.mention(), None))?;
    let Some(laid) = layout_of(check, member, type_)? else {
        return Ok(None);
    };
    let result = rep_type(check, member, type_, value)?;
    rep_of(check, member, rep, type_, value, laid, result)
}

/// `layout(T)` at its weak head, by the member stated beside `rep`.
fn layout_of(
    check: &mut Converting<'_, '_>,
    rep: RigidNode,
    type_: Value,
) -> Result<Option<Value>, Wrong> {
    let Some(Known::Rep { layout }) = check.known_name(rep.global()) else {
        return Ok(None);
    };
    let layout = check.companion(rep.global(), layout)?;
    let layout = Value::rigid(check.state_mut().bare(layout)?);
    let arguments = check.state_mut().run_of(&[type_]);
    let (writer, machine) = check.work_and_state();
    let call = machine.eliminate_value(writer, layout, Elimination::Apply(arguments))?;
    check.weak_head(call).map(Some)
}

/// The type `rep` states at a type and a value: `Rep(layout(T))`.
fn rep_type(
    check: &mut Converting<'_, '_>,
    rep: RigidNode,
    type_: Value,
    value: Value,
) -> Result<Value, Wrong> {
    let (writer, machine) = check.work_and_state();
    let declared = machine.declared_type(writer, rep.mention())?;
    let Some(closure) = check.weak_head(declared)?.as_it_stands().function_type() else {
        return Err(Wrong::malformed());
    };
    let mut telescope = check.telescope_of(closure)?;
    check.give(&mut telescope, type_)?;
    check.give(&mut telescope, value)?;
    check.result(&telescope)
}

/// The former and the arguments of a type at its weak head.
fn former_of(check: &mut Converting<'_, '_>, type_: Value) -> Result<Applied, Wrong> {
    let Some(node) = check
        .weak_head(type_)?
        .as_it_stands()
        .member_applied(check.state().region())
    else {
        return Ok(None);
    };
    let given = node.given();
    let mut arguments = Vec::with_capacity(given.count() as usize);
    for position in 0..given.count() {
        arguments.push(
            check
                .state()
                .region()
                .argument(given, position)
                .ok_or(Wrong::malformed())?,
        );
    }
    Ok(Some((node, arguments)))
}

/// `rep` of a value of a type whose layout is `laid`, of the type
/// `result`.
fn rep_of(
    check: &mut Converting<'_, '_>,
    member: RigidNode,
    rep: Value,
    type_: Value,
    value: Value,
    laid: Value,
    result: Value,
) -> Result<Option<Value>, Wrong> {
    let Some(node) = layout_node(check, laid)? else {
        return Ok(None);
    };
    let Some((former, arguments)) = former_of(check, type_)? else {
        // A tuple type is a record.
        return match node {
            LayoutNode::Record { fields, .. } => {
                record_rep(check, rep, type_, Fields::Projected(value), fields, result)
            }
            LayoutNode::Scalar { .. }
            | LayoutNode::Array { .. }
            | LayoutNode::Unaligned { .. }
            | LayoutNode::Field { .. }
            | LayoutNode::Erased { .. }
            | LayoutNode::End { .. }
            | LayoutNode::Tagged { .. }
            | LayoutNode::Untagged { .. }
            | LayoutNode::Choice { .. }
            | LayoutNode::Last { .. }
            | LayoutNode::Niche { .. } => Ok(None),
        };
    };
    match node {
        LayoutNode::Scalar { kind, .. } => {
            let Some(kind) = scalar_kind(check, kind)? else {
                return Ok(None);
            };
            let table = match check.known_name(former.global()) {
                Some(Known::Former { table, .. }) => table,
                _ => None,
            };
            match (kind, table) {
                (ScalarKind::Number { .. }, None)
                    if matches!(
                        check.known_name(former.global()),
                        Some(Known::FixedInteger { .. })
                    ) =>
                {
                    let [sign, width] = arguments[..] else {
                        return Ok(None);
                    };
                    rep_word(
                        check,
                        member,
                        RepWord::Integer,
                        &[sign, width, value],
                        result,
                    )
                }
                (ScalarKind::Byte {}, Some(Table::Byte)) => {
                    // The type is `List(Byte)`, the list of the byte.
                    let Some((list, items)) = former_of(check, result)? else {
                        return Ok(None);
                    };
                    let [byte] = items[..] else {
                        return Ok(None);
                    };
                    let parameters = check.state_mut().run_of(&[byte]);
                    let (writer, machine) = check.work_and_state();
                    let nil =
                        machine.constructed(writer, list, ListForm::Nil.number(), parameters)?;
                    let fields = check.state_mut().run_of(&[byte, value, nil]);
                    let (writer, machine) = check.work_and_state();
                    Ok(Some(machine.constructed(
                        writer,
                        list,
                        ListForm::Prepend.number(),
                        fields,
                    )?))
                }
                (ScalarKind::Address {}, Some(Table::Address)) => {
                    let [pointed] = arguments[..] else {
                        return Ok(None);
                    };
                    rep_word(check, member, RepWord::Address, &[pointed, value], result)
                }
                _ => Ok(None),
            }
        }
        LayoutNode::Array { .. } => {
            let [element, _] = arguments[..] else {
                return Ok(None);
            };
            rep_word(check, member, RepWord::Cells, &[element, value], result)
        }
        LayoutNode::Record { fields: chain, .. } => {
            let read = check.weak_head(type_)?.as_it_stands();
            let fields = match check.record_read(read)? {
                Some(_) => Fields::Projected(value),
                // The one constructor built of several.
                None => match constructed_fields(check, value)? {
                    Some((given, _)) => given,
                    None => return Ok(None),
                },
            };
            record_rep(check, rep, type_, fields, chain, result)
        }
        // The bytes of a value at alignment 1 are those it has at its
        // type: `rep` of what `unpack` gives.
        LayoutNode::Unaligned { .. } => {
            let [inner] = arguments[..] else {
                return Ok(None);
            };
            let Some(unpacked) = check.packing(former, false, inner, value)? else {
                return Ok(None);
            };
            let arguments = check.state_mut().run_of(&[inner, unpacked]);
            let (writer, machine) = check.work_and_state();
            Ok(Some(machine.eliminate_value(
                writer,
                rep,
                Elimination::Apply(arguments),
            )?))
        }
        LayoutNode::Tagged { constructors, .. }
        | LayoutNode::Untagged { constructors, .. }
        | LayoutNode::Niche { constructors, .. } => {
            let Some((fields, constructor)) = constructed_fields(check, value)? else {
                return Ok(None);
            };
            let (writer, machine) = check.work_and_state();
            let count = machine.constructor_mentions(writer, former.mention()).len();
            let chosen = ConstructorNumber::each(count).map(|at| at == constructor);
            choice_rep(check, rep, type_, fields, chosen, constructors, result)
        }
        LayoutNode::Field { .. }
        | LayoutNode::Erased { .. }
        | LayoutNode::End { .. }
        | LayoutNode::Choice { .. }
        | LayoutNode::Last { .. } => Ok(None),
    }
}

/// The fields of a value that is a constructor, with its number;
/// none where it is no constructor.
fn constructed_fields(
    check: &mut Converting<'_, '_>,
    value: Value,
) -> Result<ConstructedFields, Wrong> {
    let value = check.weak_head(value)?;
    let (writer, machine) = check.work_and_state();
    let Some(node) = machine.constructor_of(writer, value)? else {
        return Ok(None);
    };
    Ok(Some((
        Fields::Given {
            constructor: node.mention(),
            fields: node.fields(),
        },
        node.number(),
    )))
}

/// `rep` of a value of a type of several constructors: down the chain
/// of choices, one for each constructor in order, to the record of
/// the one `chosen` says the value is.
fn choice_rep(
    check: &mut Converting<'_, '_>,
    rep: Value,
    type_: Value,
    fields: Fields,
    mut chosen: impl Iterator<Item = bool>,
    chain: Value,
    result: Value,
) -> Result<Option<Value>, Wrong> {
    // The `.Error`s around the record, from the outside in.
    let mut around = Vec::new();
    let mut chain = chain;
    let mut result = result;
    let Some(mut this_one) = chosen.next() else {
        return Ok(None);
    };
    let record = loop {
        check.state_mut().step()?;
        match layout_node(check, chain)? {
            Some(LayoutNode::Last { record }) if this_one => break record,
            Some(LayoutNode::Choice { record, rest }) => {
                let Some((sides, sided)) = former_of(check, result)? else {
                    return Ok(None);
                };
                let [this, other] = sided[..] else {
                    return Ok(None);
                };
                if this_one {
                    let Some(inner) = chosen_record(check, rep, type_, fields, record, this)?
                    else {
                        return Ok(None);
                    };
                    let value = side(check, sides, ResultSide::Ok, [this, other], inner)?;
                    return wrapped(check, around, value);
                }
                around.push((sides, [this, other]));
                chain = rest;
                result = other;
                let Some(next) = chosen.next() else {
                    return Ok(None);
                };
                this_one = next;
            }
            _ => return Ok(None),
        }
    };
    let Some(inner) = chosen_record(check, rep, type_, fields, record, result)? else {
        return Ok(None);
    };
    wrapped(check, around, inner)
}

/// A value put inside the `.Error`s of the choices before it.
fn wrapped(
    check: &mut Converting<'_, '_>,
    around: Vec<(RigidNode, [Value; 2])>,
    inner: Value,
) -> Result<Option<Value>, Wrong> {
    let mut value = inner;
    for (sides, types) in around.into_iter().rev() {
        value = side(check, sides, ResultSide::Error, types, value)?;
    }
    Ok(Some(value))
}

/// `.Ok` or `.Error` of `Result(this, other)` at a value.
fn side(
    check: &mut Converting<'_, '_>,
    sides: RigidNode,
    side: ResultSide,
    types: [Value; 2],
    value: Value,
) -> Result<Value, Wrong> {
    let arguments = check.state_mut().run_of(&[types[0], types[1], value]);
    let (writer, machine) = check.work_and_state();
    Ok(machine.constructed(writer, sides, side.number(), arguments)?)
}

/// The record of the constructor a value is, laid out as `record`
/// (a `.Record`).
fn chosen_record(
    check: &mut Converting<'_, '_>,
    rep: Value,
    type_: Value,
    fields: Fields,
    record: Value,
    result: Value,
) -> Result<Option<Value>, Wrong> {
    let Some(LayoutNode::Record { fields: chain, .. }) = layout_node(check, record)? else {
        return Ok(None);
    };
    record_rep(check, rep, type_, fields, chain, result)
}

/// `rep` of a record: the tuple of `rep` of each field with bytes,
/// along the links of its layout, read in a loop.
fn record_rep(
    check: &mut Converting<'_, '_>,
    rep: Value,
    type_: Value,
    fields: Fields,
    chain: Value,
    result: Value,
) -> Result<Option<Value>, Wrong> {
    // The types of the fields: of the record, or of the constructor.
    let mut telescope = match fields {
        Fields::Projected(_) => {
            let read = check.weak_head(type_)?.as_it_stands();
            match check.record_read(read)? {
                Some(record) => record.telescope,
                None => return Ok(None),
            }
        }
        Fields::Given { constructor, .. } => {
            let Some((former, _)) = former_of(check, type_)? else {
                return Ok(None);
            };
            // The parameters of the type given.
            check.fields_of(former, constructor)?.0
        }
    };
    let mut heads = Vec::new();
    let mut chain = chain;
    let mut result = result;
    let mut position = 0u32;
    let unit = loop {
        check.state_mut().step()?;
        match layout_node(check, chain)? {
            Some(LayoutNode::End {}) => {
                let Some((unit, _)) = former_of(check, result)? else {
                    return Ok(None);
                };
                let (writer, machine) = check.work_and_state();
                break machine.constructed(
                    writer,
                    unit,
                    ConstructorNumber::ONLY,
                    Arguments::NONE,
                )?;
            }
            Some(LayoutNode::Erased { rest }) => {
                let Some(field) = field_at(check, fields, position)? else {
                    return Ok(None);
                };
                if let Some(telescope) = &mut telescope {
                    check.give(telescope, field)?;
                }
                position += 1;
                chain = rest;
            }
            Some(LayoutNode::Field { rest, .. }) => {
                let Some(field) = field_at(check, fields, position)? else {
                    return Ok(None);
                };
                let Some(telescope) = &mut telescope else {
                    return Err(Wrong::malformed());
                };
                let field_type = check.parameter(telescope)?;
                check.give(telescope, field)?;
                let arguments = check.state_mut().run_of(&[field_type, field]);
                let (writer, machine) = check.work_and_state();
                let head = machine.eliminate_value(writer, rep, Elimination::Apply(arguments))?;
                heads.push(head);
                // `(head: Rep(layout), tail: Rep(rest))`.
                let Some(closure) = check.weak_head(result)?.as_it_stands().tuple_type() else {
                    return Ok(None);
                };
                let mut pair = check.telescope_of(closure)?;
                check.give(&mut pair, head)?;
                result = check.parameter(&pair)?;
                position += 1;
                chain = rest;
            }
            _ => return Ok(None),
        }
    };
    let mut value = unit;
    for head in heads.into_iter().rev() {
        let pair = check.state_mut().run_of(&[head, value]);
        value = check.state_mut().values().tuple(pair);
    }
    Ok(Some(value))
}

/// The field at `position` of a record.
fn field_at(
    check: &mut Converting<'_, '_>,
    fields: Fields,
    position: u32,
) -> Result<Option<Value>, Wrong> {
    match fields {
        Fields::Projected(value) => {
            let (writer, machine) = check.work_and_state();
            Ok(Some(machine.eliminate_value(
                writer,
                value,
                Elimination::Project(position),
            )?))
        }
        Fields::Given { fields, .. } => Ok(check.state().region().argument(fields, position)),
    }
}

/// A word of `rep` at its arguments, where the block states it read
/// one and its type is the one `rep` states.
fn rep_word(
    check: &mut Converting<'_, '_>,
    member: RigidNode,
    word: RepWord,
    arguments: &[Value],
    result: Value,
) -> Result<Option<Value>, Wrong> {
    let global = member.global();
    let Some(of) = check.state_mut().block_of(global) else {
        return Ok(None);
    };
    let Some((read_global, read)) =
        check.stated_mention(Stating::RepWord(word), Some((of, global.member())))?
    else {
        return Ok(None);
    };
    // Its type at these arguments is the type `rep` states, by shape.
    let (writer, machine) = check.work_and_state();
    let declared = machine.type_by_rule(writer, read_global)?;
    let Some(closure) = check.weak_head(declared)?.as_it_stands().function_type() else {
        return Ok(None);
    };
    let mut telescope = check.telescope_of(closure)?;
    if telescope.count() as usize != arguments.len() {
        return Ok(None);
    }
    for argument in arguments {
        check.give(&mut telescope, *argument)?;
    }
    let gives = check.result(&telescope)?;
    // The shape, not the levels: the word is read at the levels of
    // the mention the block states, whatever `rep` is called at.
    if !check.levels_aside(|check| check.converts_as_it_stands(gives, result))? {
        return Ok(None);
    }
    let run = check.state_mut().run_of(arguments);
    let (writer, machine) = check.work_and_state();
    Ok(Some(machine.eliminate_value(
        writer,
        read,
        Elimination::Apply(run),
    )?))
}
