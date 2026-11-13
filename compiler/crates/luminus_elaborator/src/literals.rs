//! Literals (`language/values.md`, Literals): a number, a list, and a
//! value repeated.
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
//! A list is one node whatever its length, and its values are walked in
//! a loop, each against the type of the values of the list expected.
//! `[e; n]` is the call `replicate(n, e)` of the library.
//!
//! Not read yet: a number at an integer type whose sign or width is a
//! key, which stands as a `match` on the key (Constants and keys); a
//! float, whose literal is a call under a key; and a part, a string, an
//! array and a vector, which are values of `memory.lus`.
//!
//! Time: O(d²/81) for a number of d decimal digits
//! (`luminus_structures::natural`), and O(the values) for a list.

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{Expected, Fresh, Numeric, Standing, Typed, Value};
use luminus_structures::natural;
use luminus_syntax::{Children, Node, Token};
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab, Stop, node as at_node};
use crate::expression::{
    Operand, call_written, check_against, construct_numbered, known_name, not_read,
};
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

/// The sign and the words of a decimal number as written.
pub(crate) fn read(check: &Ck<'_>, token: Token) -> (bool, Vec<u32>) {
    let text = check.run().statement.token_text(token);
    let (negative, digits) = match text.strip_prefix('-') {
        Some(digits) => (true, digits),
        None => (false, text),
    };
    let words = natural::from_decimal(digits.as_bytes());
    (negative && !words.is_empty(), words)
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
        Numeric::Natural
        | Numeric::Fixed {
            signed: Some(_),
            bits: Some(_),
        } => Ok(check.number(Fresh::NEW, expected, negative, &words)?),
        Numeric::Integer => {
            let (constructor, field) = luminus_kernel::integer_spelling(negative, &words)
                .ok_or(Stop::from(luminus_kernel::Wrong::Malformed))?;
            construct_numbered(check, node, expected, constructor, |check, asked| {
                Ok(check.number(Fresh::NEW, asked, false, &field)?)
            })
        }
        Numeric::Fixed { .. } => Err(not_read(
            check,
            node,
            "a number at an integer type whose sign or width is a key",
        )),
        Numeric::Part => {
            let domain = crate::operators::Domain::of(check, Numeric::Part, expected.type_())?
                .ok_or(Stop::from(luminus_kernel::Wrong::Malformed))?;
            let typed = part(check, node, node, None, domain)?;
            crate::expression::checked(check, node, typed, expected)
        }
        Numeric::Other => Err(Stop::from(luminus_kernel::Wrong::NoNumber)),
    }
}

/// A part written as a number, `1`, or as `m/n` (`language/values.md`,
/// Literals, Parts): `part_fraction(m, n)` of the module of the former of
/// `Part`, which computes its one spelling. A zero in either place is
/// LUS2039, and any other number alone is no part. `bottom` is `n`, none
/// for a number alone.
pub(crate) fn part(
    check: &mut Ck<'_>,
    node: Node,
    top: Node,
    bottom: Option<Node>,
    domain: crate::operators::Domain,
) -> Elab<Typed<Unknown>> {
    let statement = check.run().statement;
    let words = |check: &Ck<'_>, node: Node| match statement.expression(node) {
        luminus_syntax::Expression::Number(token) => Some(read(check, token)),
        _ => None,
    };
    for written in std::iter::once(top).chain(bottom) {
        match words(check, written) {
            Some((false, words)) if words.is_empty() => {
                return Err(check.run_mut().error(
                    Code::PartWrittenWithZero,
                    at_node(written),
                    Message::new("a part is above zero: neither number of `m/n` is zero"),
                ));
            }
            Some((false, _)) => {}
            _ => return Err(Stop::from(luminus_kernel::Wrong::NoNumber)),
        }
    }
    if bottom.is_none() && words(check, top).is_some_and(|(_, words)| words != [1]) {
        return Err(check.run_mut().error(
            Code::TypeMismatch,
            at_node(node),
            Message::new("a part is written `1` or `m/n`: no other number alone is a part"),
        ));
    }
    let form = "a part written as a number";
    let function = crate::operators::library_in(check, node, Name::PartFraction, form, domain)?;
    let bottom = match bottom {
        Some(bottom) => Operand::Node(bottom),
        None => {
            let natural = library(check, node, Name::Natural, form)?;
            let natural = check.as_expected(&natural)?;
            let part = check.walked_apart(|check| {
                Ok::<_, Stop>(check.number(Fresh::NEW, natural, false, &[1])?)
            })?;
            Operand::Walked { node, part }
        }
    };
    call_written(
        check,
        node,
        function,
        vec![(Some("top"), Operand::Node(top)), (Some("bottom"), bottom)],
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
