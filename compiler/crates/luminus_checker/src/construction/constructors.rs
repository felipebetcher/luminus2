//! A constructor applied to its fields, with or without its type before
//! the dot (`language/syntax.md`, Inductive types).
//!
//! A constructor is written through `Checker::may_write` where a value
//! is built (`constructing`), and a record of a type from its fields
//! walked apart (`record_of`).
//!
//! Time: O(the fields and the parameters of the type).

use crate::calls::call::builds;
use crate::calls::entries::{Entries, One, argument, read_entries};
use crate::calls::written::call_with;
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Children, Node};
use luminus_checker_asking::operands::Operand;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::call::called::{Constructing, Which, constructing, entries_left_out};
use luminus_checker_tokens::call::checked::{Answer, checked, stand_at};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Message};
use luminus_names::marks::marking;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::terms::Class;
use luminus_rules::{Expected, Fresh, Nesting, Typed, Value};

/// The type a constructor is asked of, where a former stands before the
/// dot: the former as applied, or with every parameter left out, each
/// found as a binder a call leaves out is.
pub(crate) fn former_applied<'s>(
    check: &mut Walking<'s>,
    former: Node,
    typed: Typed,
) -> Stopping<Expected> {
    let value = check.typing().value(&typed)?;
    let Some((_, None)) = luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        value,
    )?
    else {
        return Ok(check.typing().as_expected(&typed)?);
    };
    let type_ = typed.type_();
    if luminus_checker_asking::shapes::kind(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        type_,
    )? != luminus_checker_asking::shapes::Kind::FunctionType
    {
        return Ok(check.typing().as_expected(&typed)?);
    };
    let telescope = check.checker.rules.converting().telescope(type_)?;
    let signs = check.checker.rules.converting().signature(&telescope)?;
    let subject = check.checker.rules.counting().subject();
    let count = signs.len();
    let applied = luminus_checker_tokens::call::checked::called(
        check,
        typed,
        &subject,
        count,
        |check, parameter| {
            let position = parameter.position;
            argument(check, former, None, parameter, &signs[position])
        },
    )?;
    Ok(check.typing().as_expected(&applied)?)
}

/// A constructor of the type expected, with its entries: the parameters of
/// the type are those the type expected gives, and the entries are the
/// fields. Its place meets its result as the place of a call does
/// (`luminus_checker_tokens`, `checked.rs`, `meeting`): the type expected
/// fixes the binders left out that its result names, the indices among
/// them.
pub(crate) fn construct<'s>(
    check: &mut Walking<'s>,
    node: Node,
    expected: Expected,
    name: Which,
    entries: Option<Children<'s>>,
) -> Stopping<Typed> {
    // A some-type is the one tuple type a constructor goes through.
    if let Some(count) =
        luminus_checker_tokens::moves::mend::pieces::fields(check.checker(), expected.type_())?
    {
        return luminus_checker_tokens::call::called::through(
            check,
            node,
            expected,
            count,
            |check, asked| check.nested(|check| construct(check, node, asked, name, entries)),
        );
    }
    let begins = luminus_checker_state::events::Event::Begins;
    luminus_checker_state::checker::happened(&mut check.checker, node, begins);
    let Constructing {
        head,
        count,
        parameters,
    } = constructing(&mut check.tokens(), node, expected.type_(), name)?;
    let declared = head.type_();
    let callee = builds(check.checker(), expected.type_())?;
    let entries = entries.into_iter().flatten();
    if luminus_checker_asking::shapes::kind(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        declared,
    )? != luminus_checker_asking::shapes::Kind::FunctionType
    {
        read_entries(
            &mut check.checker,
            node,
            entries,
            &[],
            callee,
            Entries::Values,
            One::Field,
        )?;
        return checked(&mut check.tokens(), node, head, expected);
    };
    let telescope = check.checker.rules.converting().telescope(declared)?;
    let signs = check.checker.rules.converting().signature(&telescope)?;
    let of_fields = signs.get(count..).unwrap_or(&[]);
    let fields = read_entries(
        &mut check.checker,
        node,
        entries,
        of_fields,
        callee,
        Entries::Values,
        One::Field,
    )?;
    let subject = check.checker.rules.counting().subject();
    let count_all = signs.len();
    let mut left_out = vec![parameters.is_none(); count.min(count_all)];
    left_out.extend(entries_left_out(&check.tokens(), &fields));
    let mut waiting = vec![false; count.min(count_all)];
    waiting.extend(luminus_checker_tokens::call::called::entries_waiting(
        &check.tokens(),
        &fields,
    ));
    let last = luminus_checker_tokens::call::given_last(
        &mut check.asking(),
        &telescope,
        &left_out,
        &waiting,
    )?;
    let head = luminus_checker_tokens::call::checked::inferred_here(
        &mut check.tokens().checker.rules,
        head,
    )?;
    let step = check.typing().call(Fresh::NEW, head, &subject, count_all)?;
    let written = (0..count_all)
        .map(|position| {
            position >= count && fields[position - count].is_some() && !left_out[position]
        })
        .collect();
    let meets = Some((node, written, expected.type_()));
    let built = luminus_checker_tokens::call::checked::meeting(
        check,
        last,
        step,
        meets,
        |check, parameter| {
            let position = parameter.position;
            match parameters.filter(|_| position < count) {
                Some(parameters) => {
                    let value = check
                        .checker
                        .rules
                        .converting()
                        .argument_at(parameters, position as u32)?;
                    Ok(Answer::Given(luminus_checker_asking::unify::written_back(
                        &mut check.asking(),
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
        },
    )?;
    checked(&mut check.tokens(), node, built, expected)
}

/// The constructor of that number of the type expected, over the one
/// field `field` writes against the type the constructor asks: what a
/// literal of a `type` whose values are written with a number stands
/// for, as a negative number at the `Integer`.
pub(crate) fn construct_numbered(
    check: &mut Walking<'_>,
    node: Node,
    expected: Expected,
    number: luminus_rules::terms::ConstructorNumber,
    field: impl FnOnce(&mut Walking<'_>, Expected) -> Stopping<Typed>,
) -> Stopping<Typed> {
    let Constructing {
        head,
        count,
        parameters,
    } = constructing(
        &mut check.tokens(),
        node,
        expected.type_(),
        Which::Numbered(number),
    )?;
    // A constructor of no binder is its mention.
    if luminus_checker_asking::shapes::kind(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        head.type_(),
    )? != luminus_checker_asking::shapes::Kind::FunctionType
    {
        return checked(&mut check.tokens(), node, head, expected);
    };
    let telescope = check.checker.rules.converting().telescope(head.type_())?;
    let signs = check.checker.rules.converting().signature(&telescope)?;
    let subject = check.checker.rules.counting().subject();
    let mut field = Some(field);
    let count_all = signs.len();
    let built = luminus_checker_tokens::call::checked::called(
        check,
        head,
        &subject,
        count_all,
        |check, parameter| {
            let position = parameter.position;
            match parameters.filter(|_| position < count) {
                Some(parameters) => {
                    let value = check
                        .checker
                        .rules
                        .converting()
                        .argument_at(parameters, position as u32)?;
                    Ok(luminus_checker_asking::unify::written_back(
                        &mut check.asking(),
                        value,
                        parameter.expected,
                    )?)
                }
                None => match field.take() {
                    Some(field) => {
                        let typed = field(check, parameter.expected)?;
                        checked(&mut check.tokens(), node, typed, parameter.expected)
                    }
                    None => Err(Stop::from(luminus_rules::Wrong::ArgumentCount)),
                },
            }
        },
    )?;
    checked(&mut check.tokens(), node, built, expected)
}

/// A record of a type from its fields, each a part walked apart: the
/// tuple, or the one constructor of the `type` at the parameters the type
/// gives, checked in one go (`records.rs`).
pub(crate) fn record_of(
    check: &mut Walking<'_>,
    node: Node,
    type_: Value,
    parts: Vec<Operand>,
) -> Stopping<Typed> {
    let written = check.checker.rules.writing().written_typed(type_)?;
    let expected = check.typing().as_expected(&written)?;
    if check
        .checker
        .rules
        .converting()
        .settled_head(type_)?
        .tuple_type()
        .is_some()
    {
        let mut parts: Vec<Option<Operand>> = parts.into_iter().map(Some).collect();
        let count = parts.len();
        return luminus_checker_tokens::call::checked::tupled(
            check,
            expected,
            count,
            |check, parameter| {
                let Some(Operand::Walked { node: at, part }) = parts[parameter.position].take()
                else {
                    return Err(Stop::from(luminus_rules::Wrong::malformed()));
                };
                stand_at(check.tokens().checker, at_node(at));
                checked(&mut check.tokens(), at, part, parameter.expected)
            },
        );
    }
    let Constructing {
        head,
        count,
        parameters,
    } = constructing(&mut check.tokens(), node, type_, Which::Only)?;
    let mut operands: Vec<Operand> = Vec::with_capacity(count + parts.len());
    for position in 0..count {
        let Some(parameters) = parameters else {
            return Err(luminus_rules::Wrong::malformed().into());
        };
        let value = check
            .checker
            .rules
            .converting()
            .argument_at(parameters, position as u32)?;
        let part = luminus_rules::Typing::part_apart(check, |check| {
            Ok::<_, Stop>(check.checker.rules.writing().written_typed(value)?)
        })?;
        operands.push(Operand::Walked { node, part });
    }
    operands.extend(parts);
    let subject = check.checker.rules.counting().subject();
    let built = call_with(check, node, head, subject, operands, None)?;
    checked(&mut check.tokens(), node, built, expected)
}

/// The mark, whether it is `constant`, and the type of a type written
/// at the head of a binder or of a statement (`luminus_names`, `marks.rs`).
pub(crate) fn marked_type(check: &Walking<'_>, declared_type: Node) -> (Option<Class>, bool, Node) {
    marking(check.checker.here.statement(), declared_type).of_binder(declared_type)
}

/// A constructor called on its entries, against the type expected: an
/// operand whose primary is the constructor.
#[inline(never)]
pub(crate) fn construct_called<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (primary, mut postfixes): (Node, Children<'s>),
    expected: Expected,
) -> Stopping<Typed> {
    let statement = check.checker.here.statement();
    let name = statement
        .expression(primary)
        .constructor()
        .ok_or(luminus_rules::Wrong::malformed())?;
    match (
        postfixes.next().map(|node| statement.postfix(node).call()),
        postfixes.next(),
    ) {
        (Some(Some(entries)), None) => {
            construct(check, node, expected, Which::Name(name), Some(entries))
        }
        // What follows reads the constructor's value, which takes its type
        // from nothing around it (`language/syntax.md`, Application,
        // Constructors).
        _ => Err(check.checker.error(
            Code::ConstructorWithoutType,
            at_node(node),
            Message::new(""),
        )),
    }
}
