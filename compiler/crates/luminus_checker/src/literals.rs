//! Literals (`language/values.md`, Literals): a number, a float, a list,
//! a value repeated, a string, and the address of a constant.
//!
//! A number is typed by the type expected of it, and its fit is a hole
//! that computation answers first. At the `Natural` and at an integer
//! type of a closed sign and width that it fits it is one node that
//! states its type, which the rule checks it against: a number
//! below zero at the `Natural` is a value of another type (LUS2001). At
//! an integer type whose sign or width is open (a key, or any variable),
//! or that it does not fit, it is `convert(x = n).to` of
//! `fixed_integers.lus`, `n` the literal at its word, `u64` or `i64`
//! below zero (`converted`): the two holes `convert` owes are the fit,
//! decided at the end of the statement as any hole is, by computation,
//! decided arithmetic, a contradiction in scope and cases on the key, and
//! one that fails is LUS2015 at the literal (`deciders.rs`, `reported`,
//! through `Logs::literal_fits`). In each copy the sign and the width are
//! closed and the call computes to the literal (`luminus_rules`,
//! `equation.rs`): one immediate. Go checks a constant converted to a
//! type parameter against each type of its type set at the definition;
//! this is that with a proposition, so a hypothesis or a contradiction
//! settles a case. A form of the rules for a number with a proof would need a
//! statement of the fit the rules trust; `convert` is one, with its
//! lemma in `model/`. At the `Integer` it is the constructor of its sign
//! over a number. Where the type expected is an unknown the number
//! waits, as any part whose walk reads a type (`walk.rs`), and is decided
//! when its definition ends, before anything else: it is a `Natural`, or
//! an `Integer` below zero, where nothing runs, and cannot be inferred
//! where code runs, since no integer type is the default.
//!
//! Where a `Part` or a `Rational` is expected, a number is `fraction(n,
//! 1)` of the module of its type (`fraction_of`, with `Role::PartFraction`
//! and `Role::RationalFraction`), LUS2039 for a part not above zero. A
//! number of the integers where a part or a rational is expected is
//! LUS2001 with its conversion named (`expression.rs`,
//! `conversion_named`).
//!
//! A float is `from_bits(p, bits).x`, a value form, at the precision `p`
//! of its type: the bits are those Rust's reading of the decimal gives at
//! `f32` or `f64` (`float_at`), so the rules read nothing of the
//! decimal. At a precision that is a key it is `float_literal(p, single,
//! double)` of `floats.lus`, a `match` on the precision, one literal for
//! each of its values, each the decimal rounded once.
//!
//! A list is one node whatever its length, and its values are walked in
//! a loop, each against the type of the values of the list expected.
//! `[e; n]` is the call `replicate(n, e)` of the library.
//!
//! A string is its bytes as the program wrote them, a key of
//! `text_address` of `memory.lus` where code runs and of `text_of` where
//! nothing does (`string`): the zero after them is the lowering's, laid
//! at the address, and no value holds it. `.pointer` of a constant is `constant_address`
//! of its value, a key (`constant_address`; `expression.rs`, `operand`).
//! The `Frozen` of each, of `text_frozen` and `constant_frozen`, is read
//! by the search where no access answers (`tokens/`, `thawed`).
//!
//! A number of more than 64 bits is a value of no integer type: its fit
//! is `Empty`, and it is `absurd()` of the prelude, which a contradiction
//! in scope decides, as any fit that fails where no value reaches.
//!
//! Where a vector is expected, a list is `splat` of its first item, then
//! `insert` of each other at its lane, and `[e; n]` is `splat(e)`
//! (`vector`). An array is read in `arrays.rs`.
//!
//! Time: O(d²/81) for a number of d decimal digits
//! (`luminus_structures::natural`), and O(the values) for a list. A
//! number its type does not show fitting costs a call and two holes, a
//! hole what its deciders cost, cases the values of the keys it splits.
//! A vector literal of `n` items is `n` calls and `n - 1` holes of a lane
//! below the count, each computed, and a count of lanes found among the
//! constructors of the lanes.

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_rules::{Expected, Fresh, Numeric, Standing, Typed, Value, enumerations};
use luminus_structures::natural;
use luminus_syntax::{Children, Node, Token};

use crate::constructors::construct_numbered;
use crate::elaboration::{Elab, Elaborator, Stop, node as at_node};
use crate::expression::{Operand, call_written, check_against, role_mention};
use crate::role_table::Role;
use crate::stages::fits;
use crate::walk::{Step, postpone};

/// A name of the library that a form of the language stands for, with
/// its type: LUS1004, naming the form, where the run has none.
pub(crate) fn library(
    check: &mut Elaborator<'_>,
    node: Node,
    name: Role,
    form: &'static str,
) -> Elab<Typed> {
    match role_mention(check, name)? {
        Some(found) => Ok(found),
        None => Err(missing(check, node, name, form)),
    }
}

/// What is said where a form reads a role that no declaration of the run
/// plays, or none the file sees (LUS1004, `language/library.md`, Roles).
pub(crate) fn missing(
    check: &mut Elaborator<'_>,
    node: Node,
    name: Role,
    form: &'static str,
) -> Stop {
    check.elaboration.error_found_by(
        Code::UnknownName,
        "library.md#roles",
        at_node(node),
        Message::new("{form} reads the role `{name}`, which no declaration of this run plays")
            .with("form", Named::Text(form.to_owned()))
            .with("name", Named::Text(name.name().to_owned())),
    )
}

/// A type of the library as a value.
fn library_type(
    check: &mut Elaborator<'_>,
    node: Node,
    name: Role,
    form: &'static str,
) -> Elab<Value> {
    let typed = library(check, node, name, form)?;
    Ok(check.value(&typed)?)
}

/// The sign and the words of a number as written.
pub(crate) fn read(check: &Elaborator<'_>, token: Token) -> (bool, Vec<u32>) {
    luminus_syntax::number_value(check.elaboration.statement.token_text(token))
}

/// A number at an integer type that computation does not show it fits:
/// one whose sign or width is open, or closed and too narrow. It is
/// `convert(x = n).to` of `fixed_integers.lus`, with `n` the literal at
/// its word, `u64` or `i64` below zero, and the two holes `convert` owes
/// decided as any hole is: by computation, decided arithmetic, a
/// contradiction in scope, or cases on the sign and the width. A hole
/// that fails is LUS2015 at the literal (`deciders.rs`, `reported`). In
/// each copy the sign and the width are closed, and the call computes to
/// the literal of the type (`luminus_rules`, `equation.rs`).
fn converted(
    check: &mut Elaborator<'_>,
    node: Node,
    expected: Expected,
    negative: bool,
    words: &[u32],
) -> Elab<Typed> {
    let form = "a number at an integer type";
    // A number no word holds is a value of no integer type: its fit is
    // `Empty`, and where a contradiction gives it the number is no value,
    // as any code no value reaches (`absurd` of the prelude).
    if !fits_a_word(negative, words) {
        let function = library(check, node, Role::Absurd, form)?;
        let first = crate::elaboration::unknowns(check).len();
        let built = call_written(check, node, function, Vec::new())?;
        fit_holes(check, first, &["e"], expected);
        return crate::expression::checked(check, node, built, expected);
    }
    // The type is read where nothing runs, and written back.
    let reading = check.read_type();
    let word = word_type(check, node, negative, form)?;
    let word = reading.answer(check, word)?;
    let word = check.written_typed(word)?;
    let at_word = check.as_expected(&word)?;
    let number = luminus_rules::Typing::part_apart(check, |check| {
        Ok::<_, Stop>(check.number(Fresh::NEW, at_word, negative, words)?)
    })?;
    let function = library(check, node, Role::Convert, form)?;
    let first = crate::elaboration::unknowns(check).len();
    let built = call_written(
        check,
        node,
        function,
        vec![(Some("x"), Operand::Walked { node, part: number })],
    )?;
    fit_holes(check, first, &["fits", "under"], expected);
    let to = crate::expression::field_written(check, built, 0)?;
    crate::expression::checked(check, node, to, expected)
}

/// LUS2015: a literal whose fit failed (`language/values.md`, Literals).
/// At a type of a closed sign and width the message names the type and
/// its range; at another it is what the hole read, `failed`.
pub(crate) fn does_not_fit(
    check: &mut Elaborator<'_>,
    node: Node,
    token: Token,
    type_: Value,
    failed: Message,
) -> Stop {
    let literal = check.elaboration.statement.token_text(token).to_owned();
    let closed = match check.numeric(type_) {
        Ok(Numeric::Fixed {
            signed: Some(signed),
            bits: Some(bits),
        }) => Some((signed, bits)),
        _ => None,
    };
    let Some((signed, bits)) = closed else {
        let type_ = crate::printer::printed(check, type_);
        let (negative, words) = read(check, token);
        if !fits_a_word(negative, &words) {
            return check.elaboration.error(
                Code::IntegerLiteralDoesNotFit,
                at_node(node),
                Message::new(
                    "`{literal}` is no value of `{type}`: no integer type holds a number of more than 64 bits",
                )
                .with("literal", Named::Text(literal))
                .with("type", Named::Text(type_)),
            );
        }
        let message = failed
            .with("literal", Named::Text(literal))
            .with("type", Named::Text(type_))
            .reworded(
                "`{literal}` is no value of `{type}`: `{goal}` fails where {values}; the hypotheses read are {hypotheses}",
            );
        return check
            .elaboration
            .error(Code::IntegerLiteralDoesNotFit, at_node(node), message);
    };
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
    let type_ = crate::printer::printed(check, type_);
    check.elaboration.error(
        Code::IntegerLiteralDoesNotFit,
        at_node(node),
        Message::new("`{literal}` is no value of `{type}`, whose values are {lowest} to {highest}")
            .with("literal", Named::Text(literal))
            .with("type", Named::Text(type_))
            .with("lowest", Named::Text(lowest))
            .with("highest", Named::Text(highest)),
    )
}

/// The holes a call made since `first` for the binders `names`: the fit
/// of a literal at the type `expected` of it, which LUS2015 names
/// (`deciders.rs`, `reported`).
fn fit_holes(check: &mut Elaborator<'_>, first: usize, names: &[&str], expected: Expected) {
    let count = crate::elaboration::unknowns(check).len();
    for index in first..count {
        let entry = crate::elaboration::unknowns(check).at(index).clone();
        if let crate::unknowns::Purpose::Binder {
            name: Some(name), ..
        } = &entry.role
            && names.contains(&name.as_str())
        {
            let unknown = entry.unknown;
            check
                .elaboration
                .logs
                .hole_fails
                .insert(unknown, crate::deciders::Failing::Literal(expected.type_()));
        }
    }
}

/// Whether a number is a value of `u64`, or of `i64` below zero: of
/// some integer type.
fn fits_a_word(negative: bool, words: &[u32]) -> bool {
    if negative {
        natural::difference(words, &[1]).is_some_and(|below| natural::bits(&below) < 64)
    } else {
        natural::bits(words) <= 64
    }
}

/// The word a literal is converted from: `u64`, or `i64` below zero.
fn word_type(
    check: &mut Elaborator<'_>,
    node: Node,
    negative: bool,
    form: &'static str,
) -> Elab<Typed> {
    let former = library(check, node, Role::FixedInteger, form)?;
    let subject = check.subject();
    // The constructors of `Sign` and `Width`, numbered as the rules
    // read them (`luminus_rules`, `enumerations.rs`).
    let built = crate::call::called(check, former, &subject, 2, |check, parameter| {
        let number = match parameter.position {
            0 if negative => enumerations::Sign::Signed.number(),
            0 => enumerations::Sign::Unsigned.number(),
            _ => enumerations::Width::Bits64.number(),
        };
        construct_numbered(check, node, parameter.expected, number, |_, _| {
            Err(Stop::from(luminus_rules::Wrong::Malformed))
        })
    })?;
    Ok(built)
}

/// A number against the type expected of it, or with a type to be
/// found where none is. `forced` says its definition ends: a number
/// whose type is still an unknown is decided.
pub(crate) fn number(
    check: &mut Elaborator<'_>,
    node: Node,
    token: Token,
    expected: Option<Expected>,
    forced: bool,
) -> Elab<Typed> {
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
            return Err(check.elaboration.error_found_by(
                Code::CannotInfer,
                "values.md#literals",
                at_node(node),
                Message::new(
                    "nothing gives the type of this number: no integer type is the default",
                ),
            ));
        }
        if check.waits_on(expected.type_())?.is_none() {
            return Err(check.elaboration.error_found_by(
                Code::CannotInfer,
                "values.md#literals",
                at_node(node),
                Message::new("nothing gives the sign and the width of the type of this number"),
            ));
        }
        let name = if negative {
            Role::Integer
        } else {
            Role::Natural
        };
        let default = library_type(check, node, name, "a number that nothing gives a type")?;
        fits(check, default, expected.type_(), at_node(node))?;
    }
    match check.numeric(expected.type_())? {
        Numeric::Natural => Ok(check.number(Fresh::NEW, expected, negative, &words)?),
        Numeric::Fixed {
            signed: Some(_),
            bits: Some(_),
        } => match check.number(Fresh::NEW, expected, negative, &words) {
            Err(luminus_rules::Refusal::Wrong(luminus_rules::Wrong::DoesNotFit)) => {
                converted(check, node, expected, negative, &words)
            }
            answer => Ok(answer?),
        },
        Numeric::Integer => {
            let (constructor, field) = luminus_rules::integer_spelling(negative, &words)
                .ok_or(Stop::from(luminus_rules::Wrong::Malformed))?;
            construct_numbered(check, node, expected, constructor, |check, asked| {
                Ok(check.number(Fresh::NEW, asked, false, &field)?)
            })
        }
        Numeric::Fixed { .. } => converted(check, node, expected, negative, &words),
        Numeric::Part => {
            if negative || words.is_empty() {
                return Err(check.elaboration.error(
                    Code::PartWrittenWithZero,
                    at_node(node),
                    Message::new("a part is above zero: no part is written with zero or below it"),
                ));
            }
            let typed = fraction_of(check, node, Role::PartFraction)?;
            crate::expression::checked(check, node, typed, expected)
        }
        Numeric::Rational => {
            let typed = fraction_of(check, node, Role::RationalFraction)?;
            crate::expression::checked(check, node, typed, expected)
        }
        Numeric::Float { double } => float_at(check, node, expected, double),
        Numeric::Other => Err(Stop::from(luminus_rules::Wrong::NoNumber)),
    }
}

/// A float literal, `1.5` or `6.02e23`, against the type expected of it;
/// it waits on that type as a number does.
pub(crate) fn float(
    check: &mut Elaborator<'_>,
    node: Node,
    expected: Option<Expected>,
) -> Elab<Typed> {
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
        _ => Err(check.elaboration.error_found_by(
            Code::TypeMismatch,
            "values.md#literals",
            at_node(node),
            Message::new("a float stands where no float is expected"),
        )),
    }
}

/// The float of a decimal at a float type (`language/values.md`,
/// Literals, Floats): the nearest float, ties to the even last digit, an
/// infinity past the largest, which Rust's reading of `f32` and `f64`
/// gives. It stands as `from_bits(precision, bits).x`, a value form, so
/// the rules read nothing of the decimal.
fn float_at(
    check: &mut Elaborator<'_>,
    node: Node,
    expected: Expected,
    double: Option<bool>,
) -> Elab<Typed> {
    let statement = check.elaboration.statement;
    let text: String = statement
        .token_text(statement.first_token(node))
        .chars()
        .filter(|&character| character != '_')
        .collect();
    let bits = |double: bool| -> Elab<Vec<u32>> {
        let bits = if double {
            text.parse::<f64>().map(f64::to_bits)
        } else {
            text.parse::<f32>().map(|x| u64::from(x.to_bits()))
        };
        let bits = bits.map_err(|_| Stop::from(luminus_rules::Wrong::Malformed))?;
        Ok(natural::from_word(bits))
    };
    let precision =
        match crate::shapes::called(check, crate::shapes::Stands::AsItStands, expected.type_())? {
            Some((_, Some(arguments))) if arguments.count() == 1 => {
                check.argument_at(arguments, 0)?
            }
            _ => return Err(Stop::from(luminus_rules::Wrong::Malformed)),
        };
    let subject = check.subject();
    // At a precision that is a key, one literal for each of its values.
    let Some(double) = double else {
        let (single, double) = (bits(false)?, bits(true)?);
        let form = "a float at a precision that is a key";
        let function = crate::literals::library(check, node, Role::FloatLiteral, form)?;
        let built =
            crate::call::called(
                check,
                function,
                &subject,
                3,
                |check, parameter| match parameter.position {
                    0 => Ok::<_, Stop>(crate::unify::written_back(
                        check,
                        precision,
                        parameter.expected,
                    )?),
                    1 => Ok(check.number(Fresh::NEW, parameter.expected, false, &single)?),
                    _ => Ok(check.number(Fresh::NEW, parameter.expected, false, &double)?),
                },
            )?;
        return crate::expression::checked(check, node, built, expected);
    };
    let words = bits(double)?;
    let form = "a float";
    let function = crate::literals::library(check, node, Role::FromBits, form)?;
    let built = crate::call::called(
        check,
        function,
        &subject,
        2,
        |check, parameter| match parameter.position {
            0 => Ok::<_, Stop>(crate::unify::written_back(
                check,
                precision,
                parameter.expected,
            )?),
            _ => Ok(check.number(Fresh::NEW, parameter.expected, false, &words)?),
        },
    )?;
    let float = crate::expression::field_written(check, built, 0)?;
    crate::expression::checked(check, node, float, expected)
}

/// A number where a part or a rational is expected (`language/values.md`,
/// Literals, Parts): the member `fraction` of the module of its type at
/// the number and `1`, which computes its one spelling.
fn fraction_of(check: &mut Elaborator<'_>, node: Node, fraction: Role) -> Elab<Typed> {
    let form = "a number where a part or a rational is expected";
    let function = crate::literals::library(check, node, fraction, form)?;
    let natural = library(check, node, Role::Natural, form)?;
    let natural = check.as_expected(&natural)?;
    let one = luminus_rules::Typing::part_apart(check, |check| {
        Ok::<_, Stop>(check.number(Fresh::NEW, natural, false, &[1])?)
    })?;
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
    check: &mut Elaborator<'s>,
    items: Children<'s>,
    expected: Expected,
) -> Elab<Typed> {
    let items: Vec<Node> = items.collect();
    let count = items.len();
    let step = check.list(Fresh::NEW, expected, count)?;
    crate::parts::driven(check, step, |check, position, expected| {
        let asked = crate::parts::asked(expected)?;
        let began = check.began();
        let typed = check_against(check, items[position], asked)?;
        crate::front::named(check, items[position], began, typed)
    })
}

/// `[e; n]`: `replicate(n, e)` of the library.
pub(crate) fn repeated(
    check: &mut Elaborator<'_>,
    node: Node,
    item: Node,
    count: Node,
) -> Elab<Typed> {
    let function = library(check, node, Role::Replicate, "a value repeated, `[e; n]`,")?;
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

/// What a vector literal is written of: its items, or one item and a
/// count.
pub(crate) enum VectorItems {
    Listed(Vec<Node>),
    Repeated { item: Node, count: Node },
}

/// A list where a vector is expected (`language/memory.md`, Vectors):
/// `splat` of its first item, then `insert` of each other at its lane;
/// `[e; n]` is `splat(e)`. The lanes are those expected where their count
/// is the count written, and else the lanes of that count, cast to the
/// type expected by `checked`, so a count that differs is LUS2001 there.
/// None where no vector is expected.
pub(crate) fn vector(
    check: &mut Elaborator<'_>,
    node: Node,
    items: VectorItems,
    expected: Expected,
) -> Elab<Option<Typed>> {
    let form = "a vector literal";
    if !check.is_vector_type(expected.type_())? {
        return Ok(None);
    }
    let counted = check
        .lanes_counted(expected.type_())?
        .ok_or(luminus_rules::Wrong::Malformed)?;
    let lanes_expected = check
        .known_applied(expected.type_())?
        .and_then(|(_, arguments)| arguments.get(2).copied())
        .ok_or(luminus_rules::Wrong::Malformed)?;
    let (first, rest, written) = match items {
        VectorItems::Listed(items) => {
            let Some((&first, rest)) = items.split_first() else {
                return Err(no_lanes(check, node, &[]));
            };
            let written = natural::from_word(items.len() as u64);
            (first, rest.to_vec(), Some(written))
        }
        VectorItems::Repeated { item, count } => {
            let natural = library(check, node, Role::Natural, form)?;
            let natural = check.as_expected(&natural)?;
            // The count is read for its value, which the type holds.
            let length = luminus_rules::Typing::aside(check, |check| {
                let length = check_against(check, count, natural)?;
                Ok::<_, Stop>(check.value(&length)?)
            })?;
            let written = match check.closed_natural(length)? {
                Some(written) => Some(written),
                // A count that is not closed is the count of the lanes
                // expected, or no count of lanes.
                None => match crate::unify::converted(check, length, counted)? {
                    luminus_rules::Conversion::Equal => None,
                    _ => {
                        return Err(check.elaboration.error_found_by(
                            Code::TypeMismatch,
                            "memory.md#vectors",
                            at_node(count),
                            Message::new(
                                "the count of `[e; n]` where a vector is expected is the count of its lanes, a closed number or `count(lanes)`",
                            ),
                        ));
                    }
                },
            };
            (item, Vec::new(), written)
        }
    };
    let lanes = match written {
        None => lanes_expected,
        Some(written) if check.closed_natural(counted)?.as_deref() == Some(&written[..]) => {
            lanes_expected
        }
        Some(written) => {
            let found = match natural::to_word(&written) {
                Some(wanted) => check.lanes_of_count(expected.type_(), wanted)?,
                None => None,
            };
            match found {
                Some(lanes) => lanes,
                None => return Err(no_lanes(check, node, &written)),
            }
        }
    };
    let lanes_type = check
        .type_of_value(lanes)?
        .ok_or(luminus_rules::Wrong::Malformed)?;
    let lanes_type = check.written_typed(lanes_type)?;
    let lanes_type = check.as_expected(&lanes_type)?;
    let lanes = luminus_rules::Typing::part_apart(check, |check| {
        Ok::<_, Stop>(crate::unify::written_back(check, lanes, lanes_type)?)
    })?;
    let splat = library(check, node, Role::Splat, form)?;
    let mut vector = luminus_rules::Typing::part_apart(check, |check| {
        let built = call_written(
            check,
            node,
            splat,
            vec![
                (Some("lanes"), Operand::Walked { node, part: lanes }),
                (Some("x"), Operand::Node(first)),
            ],
        )?;
        crate::expression::field_written(check, built, 0)
    })?;
    if !rest.is_empty() {
        // Each lane is a `u64`, read where nothing runs and written back.
        let reading = check.read_type();
        let word = word_type(check, node, false, form)?;
        let word = reading.answer(check, word)?;
        let word = check.written_typed(word)?;
        let at_word = check.as_expected(&word)?;
        for (lane, &item) in rest.iter().enumerate() {
            let index = natural::from_word(lane as u64 + 1);
            let index = luminus_rules::Typing::part_apart(check, |check| {
                Ok::<_, Stop>(check.number(Fresh::NEW, at_word, false, &index)?)
            })?;
            let insert = library(check, item, Role::Insert, form)?;
            let before = vector;
            vector = luminus_rules::Typing::part_apart(check, |check| {
                let built = call_written(
                    check,
                    item,
                    insert,
                    vec![
                        (Some("v"), Operand::Walked { node, part: before }),
                        (
                            Some("i"),
                            Operand::Walked {
                                node: item,
                                part: index,
                            },
                        ),
                        (Some("x"), Operand::Node(item)),
                    ],
                )?;
                crate::expression::field_written(check, built, 0)
            })?;
        }
    }
    crate::expression::checked(check, node, vector, expected).map(Some)
}

/// LUS2001: a vector literal of a count no lanes have.
fn no_lanes(check: &mut Elaborator<'_>, node: Node, count: &[u32]) -> Stop {
    check.elaboration.error_found_by(
        Code::TypeMismatch,
        "memory.md#vectors",
        at_node(node),
        Message::new(
            "no vector has {count} lanes: a vector literal has as many items as its lanes",
        )
        .with("count", Named::Text(natural::to_decimal(count))),
    )
}

/// A string (`language/values.md`, Strings): its bytes as written, a key of `text_address` of `memory.lus`, the address of the
/// bytes in read-only static data, where code runs, and of `text_of`, the
/// `Text` itself, where nothing does. The search reads its `Frozen` by its
/// address (`tokens/`).
pub(crate) fn string<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    token: luminus_syntax::Token,
) -> Elab<Typed> {
    let bytes = luminus_syntax::string_bytes(check.elaboration.statement.token_text(token));
    let name = if matches!(check.standing(), luminus_rules::Standing::Erased) {
        Role::TextOf
    } else {
        Role::TextAddress
    };
    let function = crate::cells::role(check, node, name)?.clone_walked(check)?;
    let telescope = check.telescope(function.type_())?;
    let list = check.parameter(&telescope)?;
    let part = luminus_rules::Typing::part_apart(check, |check| {
        let written = check.written_typed(list)?;
        let expected = check.as_expected(&written)?;
        let count = bytes.len();
        let step = check.list(Fresh::NEW, expected, count)?;
        crate::parts::driven(check, step, |check, position, expected| {
            let asked = crate::parts::asked(expected)?;
            let byte = luminus_structures::natural::from_word(u64::from(bytes[position]));
            Ok(check.number(Fresh::NEW, asked, false, &byte)?)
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
/// search reads its `Frozen` by its address (`tokens/`).
pub(crate) fn constant_address(check: &mut Elaborator<'_>, node: Node, value: Node) -> Elab<Typed> {
    let function = crate::cells::role(check, node, Role::ConstantAddress)?.clone_walked(check)?;
    call_written(
        check,
        node,
        function,
        vec![(Some("value"), Operand::Node(value))],
    )
}
