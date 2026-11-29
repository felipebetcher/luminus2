//! A constructor applied to its fields, with or without its type before
//! the dot (`language/syntax.md`, Inductive types).
//!
//! A constructor is written through `Elaboration::may_write` where a value
//! is built (`constructing`), and a record of a type from its fields
//! walked apart (`record_of`).
//!
//! Time: O(the fields and the parameters of the type).

use luminus_diagnostics::{Code, Message, Value as Named};

use luminus_rules::terms::{Class, Target};
use luminus_rules::{Expected, Fresh, Shape, Typed, Value};
use luminus_syntax::{Children, Node, Token};

use crate::asking::operands::Operand;
use crate::report::blame::text;
use crate::state::elaboration::{Elab, Elaborator, Stop, address, node as at_node};
use crate::tokens::checked::{checked, stand_at};
use crate::tokens::in_front::alone;
use crate::walk::call::{Answer, Entries, One, argument, read_entries};
use crate::walk::expression::{builds, call_with, left_out_of};
use crate::walk::statements::no_value;
use luminus_names::marks::marking;
use luminus_names::names::Constructor;

/// The type a constructor is asked of, where a former stands before the
/// dot: the former as applied, or with every parameter left out, each
/// found as a binder a call leaves out is.
pub(crate) fn former_applied<'s>(
    check: &mut Elaborator<'s>,
    former: Node,
    typed: Typed,
) -> Elab<Expected> {
    let value = check.value(&typed)?;
    let Some((_, None)) =
        crate::asking::shapes::called(check, crate::asking::shapes::Stands::AsItStands, value)?
    else {
        return Ok(check.as_expected(&typed)?);
    };
    let type_ = typed.type_();
    if crate::asking::shapes::kind(check, crate::asking::shapes::Stands::AsItStands, type_)?
        != crate::asking::shapes::Kind::FunctionType
    {
        return Ok(check.as_expected(&typed)?);
    };
    let telescope = check.telescope(type_)?;
    let signs = check.signature(&telescope)?;
    let subject = check.subject();
    let count = signs.len();
    let applied =
        crate::tokens::checked::called(check, typed, &subject, count, |check, parameter| {
            let position = parameter.position;
            argument(check, former, None, parameter, &signs[position])
        })?;
    Ok(check.as_expected(&applied)?)
}

/// A constructor of the type expected, with its entries: the parameters of
/// the type are those the type expected gives, and the entries are the
/// fields.
pub(crate) fn construct<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    expected: Expected,
    name: Which,
    entries: Option<Children<'s>>,
) -> Elab<Typed> {
    // A some-type is the one tuple type a constructor goes through.
    if let Some(count) = crate::tokens::pieces::fields(check, expected.type_())? {
        return crate::walk::some::through(check, node, expected, count, |check, asked| {
            check.nested(|check| construct(check, node, asked, name, entries))
        });
    }
    let Constructing {
        head,
        count,
        parameters,
    } = constructing(check, node, expected.type_(), name)?;
    let declared = head.type_();
    let callee = builds(check, expected.type_())?;
    let entries = entries.into_iter().flatten();
    if crate::asking::shapes::kind(check, crate::asking::shapes::Stands::AsItStands, declared)?
        != crate::asking::shapes::Kind::FunctionType
    {
        read_entries(
            check,
            node,
            entries,
            &[],
            callee,
            Entries::Values,
            One::Field,
        )?;
        return checked(check, node, head, expected);
    };
    let telescope = check.telescope(declared)?;
    let signs = check.signature(&telescope)?;
    let of_fields = signs.get(count..).unwrap_or(&[]);
    let fields = read_entries(
        check,
        node,
        entries,
        of_fields,
        callee,
        Entries::Values,
        One::Field,
    )?;
    let subject = check.subject();
    let count_all = signs.len();
    let mut left_out = vec![parameters.is_none(); count.min(count_all)];
    left_out.extend(left_out_of(check, &fields));
    let last = crate::tokens::given_last(check, &telescope, &left_out)?;
    let step = check.call(Fresh::NEW, head, &subject, count_all)?;
    let built = crate::tokens::checked::driven(check, last, step, |check, parameter| {
        let position = parameter.position;
        match parameters.filter(|_| position < count) {
            Some(parameters) => {
                let value = check.argument_at(parameters, position as u32)?;
                Ok(Answer::Given(crate::asking::unify::written_back(
                    check,
                    value,
                    parameter.expected,
                )?))
            }
            None => argument(
                check,
                node,
                fields[position - count],
                parameter,
                &signs[position],
            ),
        }
    })?;
    checked(check, node, built, expected)
}

/// The constructor of that number of the type expected, over the one
/// field `field` writes against the type the constructor asks: what a
/// literal of a `type` whose values are written with a number stands
/// for, as a negative number at the `Integer`.
pub(crate) fn construct_numbered(
    check: &mut Elaborator<'_>,
    node: Node,
    expected: Expected,
    number: u32,
    field: impl FnOnce(&mut Elaborator<'_>, Expected) -> Elab<Typed>,
) -> Elab<Typed> {
    let Constructing {
        head,
        count,
        parameters,
    } = constructing(check, node, expected.type_(), Which::Numbered(number))?;
    // A constructor of no binder is its mention.
    if crate::asking::shapes::kind(
        check,
        crate::asking::shapes::Stands::AsItStands,
        head.type_(),
    )? != crate::asking::shapes::Kind::FunctionType
    {
        return checked(check, node, head, expected);
    };
    let telescope = check.telescope(head.type_())?;
    let signs = check.signature(&telescope)?;
    let subject = check.subject();
    let mut field = Some(field);
    let count_all = signs.len();
    let built =
        crate::tokens::checked::called(check, head, &subject, count_all, |check, parameter| {
            let position = parameter.position;
            match parameters.filter(|_| position < count) {
                Some(parameters) => {
                    let value = check.argument_at(parameters, position as u32)?;
                    Ok(crate::asking::unify::written_back(
                        check,
                        value,
                        parameter.expected,
                    )?)
                }
                None => match field.take() {
                    Some(field) => {
                        let typed = field(check, parameter.expected)?;
                        checked(check, node, typed, parameter.expected)
                    }
                    None => Err(Stop::from(luminus_rules::Wrong::ArgumentCount)),
                },
            }
        })?;
    checked(check, node, built, expected)
}

/// Which constructor of the type expected a value is written with.
#[derive(Clone, Copy)]
pub(crate) enum Which {
    /// The one of that name, or the one with no name.
    Name(Option<Token>),
    /// The only one the type has: what a block with no value gives.
    Only,
    /// The one of that number: what a literal of the type stands for.
    Numbered(u32),
}

/// The constructor a value is written with, found in the type expected.
struct Constructing {
    /// The mention of the constructor.
    head: Typed,
    /// How many of its binders are parameters of the type.
    count: usize,
    /// The arguments of the type expected, which give those parameters.
    parameters: Option<luminus_rules::Arguments>,
}

/// A record of a type from its fields, each a part walked apart: the
/// tuple, or the one constructor of the `type` at the parameters the type
/// gives, checked in one go (`walk/records.rs`).
pub(crate) fn record_of(
    check: &mut Elaborator<'_>,
    node: Node,
    type_: Value,
    parts: Vec<Operand>,
) -> Elab<Typed> {
    let written = check.written_typed(type_)?;
    let expected = check.as_expected(&written)?;
    if matches!(check.weak_head(type_)?, Value::TupleType(_)) {
        let mut parts: Vec<Option<Operand>> = parts.into_iter().map(Some).collect();
        let count = parts.len();
        return crate::tokens::checked::tupled(check, expected, count, |check, parameter| {
            let Some(Operand::Walked { node: at, part }) = parts[parameter.position].take() else {
                return Err(Stop::from(luminus_rules::Wrong::Malformed));
            };
            stand_at(check, at_node(at));
            checked(check, at, part, parameter.expected)
        });
    }
    let Constructing {
        head,
        count,
        parameters,
    } = constructing(check, node, type_, Which::Only)?;
    let mut operands: Vec<Operand> = Vec::with_capacity(count + parts.len());
    for position in 0..count {
        let Some(parameters) = parameters else {
            return Err(luminus_rules::Wrong::Malformed.into());
        };
        let value = check.argument_at(parameters, position as u32)?;
        let part = luminus_rules::Typing::part_apart(check, |check| {
            Ok::<_, Stop>(check.written_typed(value)?)
        })?;
        operands.push(Operand::Walked { node, part });
    }
    operands.extend(parts);
    let subject = check.subject();
    let built = call_with(check, node, head, subject, operands, None)?;
    checked(check, node, built, expected)
}

/// Finds the constructor of a name among those of the type expected. It
/// stands apart from `construct`, which nests once for each level of a
/// value written with constructors, so that the frame of that walk holds
/// none of this.
#[inline(never)]
fn constructing(
    check: &mut Elaborator<'_>,
    node: Node,
    expected: Value,
    which: Which,
) -> Elab<Constructing> {
    let statement = check.elaboration.statement;
    let written = match which {
        Which::Name(name) => name.map(|name| statement.token_text(name)),
        Which::Only | Which::Numbered(_) => None,
    };
    let weak = check.weak_head(expected)?;
    let (shape, _) = check.shape(weak)?;
    let (mentioned, parameters) = match shape {
        Shape::Rigid(mentioned, parameters) => (mentioned, parameters),
        Shape::Unknown { .. } => {
            return Err(check.elaboration.error(
                Code::ConstructorWithoutType,
                at_node(node),
                Message::new(""),
            ));
        }
        _ => return Err(unknown_constructor(check, node, written, &[], expected)),
    };
    let Some(constructors) = check
        .elaboration
        .constructors(mentioned.block, mentioned.member)
        .map(<[Constructor]>::to_vec)
    else {
        // A declared former: no constructor, and no value of every
        // entry left out.
        return Err(match which {
            Which::Only => no_value(check, node),
            Which::Name(_) | Which::Numbered(_) => {
                unknown_constructor(check, node, written, &[], expected)
            }
        });
    };
    let number = match which {
        Which::Name(_) => constructors
            .iter()
            .position(|constructor| constructor.name.as_deref() == written),
        Which::Only => alone(check, weak)?.map(|number| number as usize),
        Which::Numbered(number) => {
            Some(number as usize).filter(|number| *number < constructors.len())
        }
    };
    let Some(number) = number else {
        return Err(match which {
            Which::Name(_) | Which::Numbered(_) => {
                unknown_constructor(check, node, written, &constructors, expected)
            }
            Which::Only => no_value(check, node),
        });
    };
    let constructor = &constructors[number];
    check
        .elaboration
        .may_write(address(mentioned.block), constructor, at_node(node))?;
    // The parameters of the type come from the type expected; its
    // indices are what the constructor gives.
    let count = check
        .fields_at(expected, number as u32)?
        .map_or(0, |telescope| telescope.given() as usize);

    let target = match mentioned.block {
        None => Target::Own(constructor.member),
        Some(block) => check.check.import(block, constructor.member),
    };
    let head = check.mention(Fresh::NEW, target)?;
    Ok(Constructing {
        head,
        count,
        parameters,
    })
}

pub(crate) fn unknown_constructor(
    check: &mut Elaborator<'_>,
    node: Node,
    written: Option<&str>,
    constructors: &[Constructor],
    type_: Value,
) -> Stop {
    let type_text = crate::report::printer::printed(check, type_);
    unknown_constructor_of(check, node, written, constructors, type_text)
}

/// LUS2024 with the type expected already written.
pub(crate) fn unknown_constructor_of(
    check: &mut Elaborator<'_>,
    node: Node,
    written: Option<&str>,
    constructors: &[Constructor],
    type_text: String,
) -> Stop {
    let known: Vec<Named> = constructors
        .iter()
        .map(|constructor| match &constructor.name {
            Some(name) => text(&format!(".{name}")),
            None => text(&format!("the constructor of `{type_text}`")),
        })
        .collect();
    let message = match (written, known.is_empty()) {
        (_, true) => Message::new(
            "the type expected here, `{type}`, has no constructor to build its value with: \
             it is no `type` known here, or a `type` of no constructor",
        ),
        (Some(_), false) => Message::new(
            "`{type}` has no constructor `.{name}`; its constructors are {constructors}",
        ),
        (None, false) => Message::new(
            "`{type}` has no constructor with no name; its constructors are {constructors}",
        ),
    };
    check.elaboration.error_found_by(
        Code::UnknownConstructor,
        "syntax.md#application",
        at_node(node),
        message
            .with("type", text(&type_text))
            .with("name", text(written.unwrap_or("")))
            .with("constructors", Named::List(known)),
    )
}

/// The mark, whether it is `constant`, and the type of a type written
/// at the head of a binder or of a statement (`luminus_names`, `marks.rs`).
pub(crate) fn marked_type(
    check: &Elaborator<'_>,
    declared_type: Node,
) -> (Option<Class>, bool, Node) {
    marking(check.elaboration.statement, declared_type).of_binder(declared_type)
}
