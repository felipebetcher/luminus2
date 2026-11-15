//! Literals (`language/values.md`, Literals): a number, a float, a list,
//! a value repeated, a string, and the address of a constant.
//!
//! A number is typed by the type expected of it. At the `Natural` and at
//! an integer type of a closed sign and width it is one node that
//! states its type, which the kernel's rule checks it against: a number
//! below zero at the `Natural` is a value of another type (LUS2001), and
//! one that is no value of its integer type does not fit (LUS2015). At
//! the `Integer` it is the constructor of its sign over a number. Where
//! the type expected is an unknown the number waits, as any part whose
//! walk reads a type (`walk.rs`), and is decided when its definition
//! ends, before anything else: it is a `Natural`, or an `Integer` below
//! zero, where nothing runs, and cannot be inferred where code runs,
//! since no integer type is the default.
//!
//! Where a `Part` or a `Rational` is expected, a number is `fraction(n,
//! 1)` of the module of its type (`fraction_of`, with `Name::PartFraction`
//! and `Name::RationalFraction`), LUS2039 for a part not above zero. A
//! number of the integers where a part or a rational is expected is
//! LUS2001 with its conversion named (`expression.rs`,
//! `conversion_named`).
//!
//! A float is `from_bits(p, bits).x`, a value form, at the precision `p`
//! of its type: the bits are those Rust's reading of the decimal gives at
//! `f32` or `f64` (`float_at`), so the kernel reads nothing of the
//! decimal.
//!
//! A list is one node whatever its length, and its values are walked in
//! a loop, each against the type of the values of the list expected.
//! `[e; n]` is the call `replicate(n, e)` of the library.
//!
//! A string is its bytes and the zero that ends them, a key of
//! `text_address` of `memory.lus` where code runs and of `text_of` where
//! nothing does (`string`). `.pointer` of a constant is `constant_address`
//! of its value, a key (`constant_address`; `expression.rs`, `operand`).
//! The `Frozen` of each, of `text_frozen` and `constant_frozen`, is read
//! by the search where no access answers (`tokens.rs`, `thawed`). A file
//! that writes a string reaches `std.memory` (`blocks.rs`,
//! `writes_cells`).
//!
//! Not read yet: a number at an integer type whose sign or width is a
//! key, which stands as a `match` on the key (Constants and keys); a
//! float at a precision that is a key; and a vector. An array is read in
//! `arrays.rs`.
//!
//! Time: O(d²/81) for a number of d decimal digits
//! (`luminus_structures::natural`), and O(the values) for a list.

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{Expected, Fresh, Numeric, Standing, Typed, Value};
use luminus_structures::natural;
use luminus_syntax::{Children, Node, Token};
use luminus_terms::Unknown;

use crate::constructors::construct_numbered;
use crate::elaboration::{Ck, Elab, Stop, node as at_node};
use crate::expression::{Operand, call_written, check_against, known_name, not_built};
use crate::library::Name;
use crate::unify::fits;
use crate::walk::{Step, postpone};

/// A name of the library that a form of the language stands for, with
/// its type: LUS1004, naming the form, where the run has none.
pub(crate) fn library(
    check: &mut Ck<'_>,
    node: Node,
    name: Name,
    form: &'static str,
) -> Elab<Typed<Unknown>> {
    match known_name(check, name)? {
        Some(found) => Ok(found),
        None => Err(missing(check, node, name, form)),
    }
}

/// What is said where a form stands for a name of the library that the
/// run does not have (LUS1004).
pub(crate) fn missing(check: &mut Ck<'_>, node: Node, name: Name, form: &'static str) -> Stop {
    check.run_mut().error(
        Code::UnknownName,
        at_node(node),
        Message::new(
            "{form} stands for `{name}` of the library, which this run does not have: give the root `std` with its prelude and its fixed integers",
        )
        .with("form", Named::Text(form.to_owned()))
        .with("name", Named::Text(name.spelling().to_owned())),
    )
}

/// A type of the library as a value.
fn library_type(
    check: &mut Ck<'_>,
    node: Node,
    name: Name,
    form: &'static str,
) -> Elab<Value<Unknown>> {
    let typed = library(check, node, name, form)?;
    Ok(check.value(&typed)?)
}

/// The sign and the words of a number as written.
pub(crate) fn read(check: &Ck<'_>, token: Token) -> (bool, Vec<u32>) {
    luminus_syntax::number_value(check.run().statement.token_text(token))
}

/// LUS2015: a literal at an integer type it does not fit, with the type
/// and its range (`language/values.md`, Literals).
fn does_not_fit(
    check: &mut Ck<'_>,
    node: Node,
    token: Token,
    expected: Expected<Unknown>,
    signed: bool,
    bits: u32,
) -> Stop {
    let power = |bits: u32| natural::shifted_left(&[1], u64::from(bits));
    let below = |number: Vec<u32>| natural::difference(&number, &[1]).unwrap_or_default();
    let (lowest, highest) = if signed {
        let half = power(bits.saturating_sub(1));
        (
            format!("-{}", natural::to_decimal(&half)),
            natural::to_decimal(&below(half)),
        )
    } else {
        ("0".to_owned(), natural::to_decimal(&below(power(bits))))
    };
    let type_ = crate::printer::printed(check, expected.type_());
    let literal = check.run().statement.token_text(token).to_owned();
    check.run_mut().error(
        Code::IntegerLiteralDoesNotFit,
        at_node(node),
        Message::new("`{literal}` is no value of `{type}`, whose values are {lowest} to {highest}")
            .with("literal", Named::Text(literal))
            .with("type", Named::Text(type_))
            .with("lowest", Named::Text(lowest))
            .with("highest", Named::Text(highest)),
    )
}

/// A number against the type expected of it, or with a type to be
/// found where none is. `forced` says its definition ends: a number
/// whose type is still an unknown is decided.
pub(crate) fn number(
    check: &mut Ck<'_>,
    node: Node,
    token: Token,
    expected: Option<Expected<Unknown>>,
    forced: bool,
) -> Elab<Typed<Unknown>> {
    let expected = match expected {
        Some(expected) => expected,
        None => crate::expression::unknown_expected(check, node)?,
    };
    let (negative, words) = read(check, token);
    // A number waits on the type expected of it, and at an integer
    // type on its sign and its width.
    let waits = match check.waits_on(expected.type_())? {
        Some(on) => Some(on),
        None => check.numeric_waits(expected.type_())?,
    };
    if let Some(on) = waits {
        if !forced {
            let step = Step::Check { node, expected };
            return postpone(check, step, Some(expected), on, at_node(node));
        }
        // No integer type is the default: where nothing runs the
        // number is of the numbers the checker reasons with.
        if !matches!(check.standing(), Standing::Erased) {
            return Err(check.run_mut().error(
                Code::CannotInfer,
                at_node(node),
                Message::new(
                    "nothing gives the type of this number: no integer type is the default",
                ),
            ));
        }
        if check.waits_on(expected.type_())?.is_none() {
            return Err(check.run_mut().error(
                Code::CannotInfer,
                at_node(node),
                Message::new("nothing gives the sign and the width of the type of this number"),
            ));
        }
        let name = if negative {
            Name::Integer
        } else {
            Name::Natural
        };
        let default = library_type(check, node, name, "a number that nothing gives a type")?;
        fits(check, default, expected.type_(), at_node(node))?;
    }
    match check.numeric(expected.type_())? {
        Numeric::Natural => Ok(check.number(Fresh::NEW, expected, negative, &words)?),
        Numeric::Fixed {
            signed: Some(signed),
            bits: Some(bits),
        } => match check.number(Fresh::NEW, expected, negative, &words) {
            Err(luminus_kernel::Refusal::Wrong(luminus_kernel::Wrong::DoesNotFit)) => {
                Err(does_not_fit(check, node, token, expected, signed, bits))
            }
            answer => Ok(answer?),
        },
        Numeric::Integer => {
            let (constructor, field) = luminus_kernel::integer_spelling(negative, &words)
                .ok_or(Stop::from(luminus_kernel::Wrong::Malformed))?;
            construct_numbered(check, node, expected, constructor, |check, asked| {
                Ok(check.number(Fresh::NEW, asked, false, &field)?)
            })
        }
        Numeric::Fixed { .. } => Err(not_built(
            check,
            node,
            "a number at an integer type whose sign or width is a key",
            "values.md#literals",
        )),
        Numeric::Part => {
            let domain = crate::operators::Domain::of(check, Numeric::Part, expected.type_())?
                .ok_or(Stop::from(luminus_kernel::Wrong::Malformed))?;
            if negative || words.is_empty() {
                return Err(check.run_mut().error(
                    Code::PartWrittenWithZero,
                    at_node(node),
                    Message::new("a part is above zero: no part is written with zero or below it"),
                ));
            }
            let typed = fraction_of(check, node, Name::PartFraction, domain)?;
            crate::expression::checked(check, node, typed, expected)
        }
        Numeric::Rational => {
            let domain = crate::operators::Domain::of(check, Numeric::Rational, expected.type_())?
                .ok_or(Stop::from(luminus_kernel::Wrong::Malformed))?;
            let typed = fraction_of(check, node, Name::RationalFraction, domain)?;
            crate::expression::checked(check, node, typed, expected)
        }
        Numeric::Float { double } => float_at(check, node, expected, double),
        Numeric::Other => Err(Stop::from(luminus_kernel::Wrong::NoNumber)),
    }
}

/// A float literal, `1.5` or `6.02e23`, against the type expected of it;
/// it waits on that type as a number does.
pub(crate) fn float(
    check: &mut Ck<'_>,
    node: Node,
    expected: Option<Expected<Unknown>>,
) -> Elab<Typed<Unknown>> {
    let expected = match expected {
        Some(expected) => expected,
        None => crate::expression::unknown_expected(check, node)?,
    };
    if let Some(on) = check.waits_on(expected.type_())? {
        let step = Step::Check { node, expected };
        return postpone(check, step, Some(expected), on, at_node(node));
    }
    match check.numeric(expected.type_())? {
        Numeric::Float { double } => float_at(check, node, expected, double),
        _ => Err(check.run_mut().error(
            Code::TypeMismatch,
            at_node(node),
            Message::new("a float stands where no float is expected"),
        )),
    }
}

/// The float of a decimal at a float type (`language/values.md`,
/// Literals, Floats): the nearest float, ties to the even last digit, an
/// infinity past the largest, which Rust's reading of `f32` and `f64`
/// gives. It stands as `from_bits(precision, bits).x`, a value form, so
/// the kernel reads nothing of the decimal.
fn float_at(
    check: &mut Ck<'_>,
    node: Node,
    expected: Expected<Unknown>,
    double: Option<bool>,
) -> Elab<Typed<Unknown>> {
    let Some(double) = double else {
        return Err(not_built(
            check,
            node,
            "a float at a precision that is a key",
            "memory.md#floats",
        ));
    };
    let statement = check.run().statement;
    let text: String = statement
        .token_text(statement.first_token(node))
        .chars()
        .filter(|&character| character != '_')
        .collect();
    let bits = if double {
        text.parse::<f64>().map(f64::to_bits)
    } else {
        text.parse::<f32>().map(|x| u64::from(x.to_bits()))
    };
    let bits = bits.map_err(|_| Stop::from(luminus_kernel::Wrong::Malformed))?;
    let domain = crate::operators::Domain::of(
        check,
        Numeric::Float {
            double: Some(double),
        },
        expected.type_(),
    )?
    .ok_or(Stop::from(luminus_kernel::Wrong::Malformed))?;
    let form = "a float";
    let function = crate::operators::library_in(check, node, Name::FromBits, form, domain)?;
    let weak = check.weak_head(expected.type_())?;
    let precision = match check.shape(weak)?.0 {
        luminus_kernel::Shape::Rigid(_, Some(arguments)) if arguments.count() == 1 => {
            check.argument_at(arguments, 0)?
        }
        _ => return Err(Stop::from(luminus_kernel::Wrong::Malformed)),
    };
    let words = natural::from_word(bits);
    let subject = check.subject();
    let built = check.call(
        Fresh::NEW,
        function,
        &subject,
        2,
        |check, parameter| match parameter.position {
            0 => Ok::<_, Stop>(check.written_back(precision, parameter.expected)?),
            _ => Ok(check.number(Fresh::NEW, parameter.expected, false, &words)?),
        },
    )?;
    let float = crate::expression::field_written(check, built, 0)?;
    crate::expression::checked(check, node, float, expected)
}

/// A number where a part or a rational is expected (`language/values.md`,
/// Literals, Parts): the member `fraction` of the module of its type at
/// the number and `1`, which computes its one spelling.
fn fraction_of(
    check: &mut Ck<'_>,
    node: Node,
    fraction: Name,
    domain: crate::operators::Domain,
) -> Elab<Typed<Unknown>> {
    let form = "a number where a part or a rational is expected";
    let function = crate::operators::library_in(check, node, fraction, form, domain)?;
    let natural = library(check, node, Name::Natural, form)?;
    let natural = check.as_expected(&natural)?;
    let one = check
        .walked_apart(|check| Ok::<_, Stop>(check.number(Fresh::NEW, natural, false, &[1])?))?;
    call_written(
        check,
        node,
        function,
        vec![
            (Some("top"), Operand::Node(node)),
            (Some("bottom"), Operand::Walked { node, part: one }),
        ],
    )
}

/// A list against the type expected of it: one node, its values walked
/// in a loop.
pub(crate) fn list<'s>(
    check: &mut Ck<'s>,
    items: Children<'s>,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    let items: Vec<Node> = items.collect();
    let count = items.len();
    check.list(Fresh::NEW, expected, count, |check, position, asked| {
        let began = check.began();
        let typed = check_against(check, items[position], asked)?;
        crate::front::named(check, items[position], &began, typed)
    })
}

/// `[e; n]`: `replicate(n, e)` of the library.
pub(crate) fn repeated(
    check: &mut Ck<'_>,
    node: Node,
    item: Node,
    count: Node,
) -> Elab<Typed<Unknown>> {
    let function = library(check, node, Name::Replicate, "a value repeated, `[e; n]`,")?;
    call_written(
        check,
        node,
        function,
        vec![
            (Some("count"), Operand::Node(count)),
            (Some("item"), Operand::Node(item)),
        ],
    )
}

/// A string (`language/values.md`, Strings): its bytes and the zero that
/// ends them, a key of `text_address` of `memory.lus`, the address of the
/// bytes in read-only static data, where code runs, and of `text_of`, the
/// `Text` itself, where nothing does. The search reads its `Frozen` by its
/// address (`tokens.rs`).
pub(crate) fn string<'s>(
    check: &mut Ck<'s>,
    node: Node,
    token: luminus_syntax::Token,
) -> Elab<Typed<Unknown>> {
    let mut bytes = luminus_syntax::string_bytes(check.run().statement.token_text(token));
    bytes.push(0);
    let name = if matches!(check.standing(), luminus_kernel::Standing::Erased) {
        Name::TextOf
    } else {
        Name::TextAddress
    };
    let home = crate::cells::home(check, node)?;
    let function = crate::cells::library_in(check, node, name, home)?.clone_walked(check)?;
    let telescope = check.telescope(function.type_())?;
    let list = check.parameter(&telescope)?;
    let part = check.walked_apart(|check| {
        let written = check.written_typed(list)?;
        let expected = check.as_expected(&written)?;
        let count = bytes.len();
        check.list(Fresh::NEW, expected, count, |check, position, asked| {
            let byte = luminus_structures::natural::from_word(u64::from(bytes[position]));
            Ok::<_, Stop>(check.number(Fresh::NEW, asked, false, &byte)?)
        })
    })?;
    call_written(
        check,
        node,
        function,
        vec![(Some("bytes"), Operand::Walked { node, part })],
    )
}

/// `.pointer` of a constant: `constant_address` of `memory.lus` at its
/// value, a key, so the address is known when the program is built. The
/// search reads its `Frozen` by its address (`tokens.rs`).
pub(crate) fn constant_address(
    check: &mut Ck<'_>,
    node: Node,
    value: Node,
) -> Elab<Typed<Unknown>> {
    let home = crate::cells::home(check, node)?;
    let function =
        crate::cells::library_in(check, node, Name::ConstantAddress, home)?.clone_walked(check)?;
    call_written(
        check,
        node,
        function,
        vec![(Some("value"), Operand::Node(value))],
    )
}
