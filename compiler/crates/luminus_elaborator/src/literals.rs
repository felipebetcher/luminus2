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
use luminus_kernel::{Numeric, Standing, Value};
use luminus_structures::natural;
use luminus_syntax::{Children, Node, Token};
use luminus_terms::{Term, Unknown};

use crate::elaboration::{Ck, Elab, Stop, node as at_node};
use crate::expression::{
    Operand, call_written, check_against, construct_numbered, door, known_name, not_read, parts,
    unknown, write_back,
};
use crate::unify::fits;
use crate::walk::{Step, postpone};

/// A name of the library that a form of the language stands for, with
/// its type: LUS1004, naming the form, where the run has none.
pub(crate) fn library(
    check: &mut Ck<'_>,
    node: Node,
    name: &'static str,
    form: &'static str,
) -> Elab<(Term, Value<Unknown>)> {
    match known_name(check, name)? {
        Some(found) => Ok(found),
        None => Err(check.run_mut().error(
            Code::UnknownName,
            at_node(node),
            Message::new(
                "{form} stands for `{name}` of the library, which this run does not have: give the root `std` with its prelude and its fixed integers",
            )
            .with("form", Named::Text(form.to_owned()))
            .with("name", Named::Text(name.to_owned())),
        )),
    }
}

/// A type of the library as a value.
fn library_type(
    check: &mut Ck<'_>,
    node: Node,
    name: &'static str,
    form: &'static str,
) -> Elab<Value<Unknown>> {
    let (term, _) = library(check, node, name, form)?;
    Ok(check.evaluate(term, luminus_kernel::Environment::EMPTY)?)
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
    expected: Option<Value<Unknown>>,
    forced: bool,
) -> Elab<(Term, Value<Unknown>)> {
    let expected = match expected {
        Some(expected) => expected,
        None => unknown(check, Value::sort(None), node)?.1,
    };
    let (negative, words) = read(check, token);
    // A number waits on the type expected of it, and at an integer
    // type on its sign and its width.
    let waits = match check.waits_on(expected)? {
        Some(on) => Some(on),
        None => check.numeric_waits(expected)?,
    };
    if let Some(on) = waits {
        if !forced {
            let step = Step::Check { node, expected };
            let typed = postpone(check, step, Some(expected), on, at_node(node))?;
            return Ok(parts(&typed));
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
        if check.waits_on(expected)?.is_none() {
            return Err(check.run_mut().error(
                Code::CannotInfer,
                at_node(node),
                Message::new("nothing gives the sign and the width of the type of this number"),
            ));
        }
        let name = if negative { "Integer" } else { "Natural" };
        let default = library_type(check, node, name, "a number that nothing gives a type")?;
        fits(check, default, expected, at_node(node))?;
    }
    let term = match check.numeric(expected)? {
        Numeric::Natural
        | Numeric::Fixed {
            signed: Some(_),
            bits: Some(_),
        } => number_at(check, expected, negative, &words)?,
        Numeric::Integer => {
            // `-n` is `.Negative(n - 1)`: every integer has one
            // spelling.
            let field = if negative {
                natural::difference(&words, &[1]).expect("below zero")
            } else {
                words
            };
            construct_numbered(
                check,
                node,
                expected,
                u32::from(negative),
                |check, type_| {
                    let term = number_at(check, type_, false, &field)?;
                    Ok(door(check, (term, type_)))
                },
            )?
        }
        Numeric::Fixed { .. } => {
            return Err(not_read(
                check,
                node,
                "a number at an integer type whose sign or width is a key",
            ));
        }
        Numeric::Other => {
            return Err(Stop::from(luminus_kernel::Wrong::NoNumber));
        }
    };
    Ok((term, expected))
}

/// The node of a number at the `Natural` or at an integer type, which
/// the kernel's rule checks it against.
fn number_at(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
    negative: bool,
    words: &[u32],
) -> Elab<Term> {
    check.number(type_, negative, words)?;
    // The type of a `Natural` is written as the `type` itself, which
    // is what evaluation reads of it.
    let stated = match check.numeric(type_)? {
        Numeric::Natural => check.weak_head(type_)?,
        _ => type_,
    };
    let stated = write_back(check, stated)?;
    Ok(check.run_mut().writer.raw().number(stated, negative, words))
}

/// A list against the type expected of it: one node, its values walked
/// in a loop.
pub(crate) fn list<'s>(
    check: &mut Ck<'s>,
    items: Children<'s>,
    expected: Value<Unknown>,
) -> Elab<Term> {
    let items: Vec<Node> = items.collect();
    let weak = check.weak_head(expected)?;
    let stated = write_back(check, weak)?;
    let written = check.run().written_terms.len();
    let depth = check.run().writer.depth();
    check.list(expected, items.len(), |check, position, type_| {
        let raised = check.raised();
        let typed = check_against(check, items[position], type_)?;
        let typed = crate::front::named(check, items[position], raised, typed)?;
        check.run_mut().push_term(typed.term());
        Ok::<_, Stop>(())
    })?;
    let run = check.run_mut();
    let terms = run.take_terms(written);
    let stated = run.raised(stated, depth);
    Ok(run.writer.raw().list(stated, &terms))
}

/// `[e; n]`: `replicate(n, e)` of the library.
pub(crate) fn repeated(
    check: &mut Ck<'_>,
    node: Node,
    item: Node,
    count: Node,
) -> Elab<(Term, Value<Unknown>)> {
    let function = library(check, node, "replicate", "a value repeated, `[e; n]`,")?;
    let function = door(check, function);
    let typed = call_written(
        check,
        node,
        function,
        vec![
            (Some("count"), Operand::Node(count)),
            (Some("item"), Operand::Node(item)),
        ],
    )?;
    Ok(parts(&typed))
}
