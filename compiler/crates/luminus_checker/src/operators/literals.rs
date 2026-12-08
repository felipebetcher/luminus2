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
//! one that fails is LUS2015 at the literal (`luminus_checker_search`, `report.rs`, `reported`,
//! through `Logs::literal_fits`). In each copy the sign and the width are
//! closed and the call computes to the literal (`luminus_rules`,
//! `equation.rs`): one immediate. Go checks a constant converted to a
//! type parameter against each type of its type set at the definition;
//! this is that with a proposition, so a hypothesis or a contradiction
//! settles a case. A form of the rules for a number with a proof would need a
//! statement of the fit the rules trust; `convert` is one, with its
//! lemma in `model/`. At the `Integer` it is the constructor of its sign
//! over a number. Where the type expected is an unknown the number
//! waits, as any part whose walk reads a type (`steps.rs`), and is decided
//! when its definition ends, before anything else: it is a `Natural`, or
//! an `Integer` below zero, where nothing runs, and cannot be inferred
//! where code runs, since no integer type is the default.
//!
//! Where a `Part` or a `Rational` is expected, a number is `fraction(n,
//! 1)` of the module of its type (`fraction_of`, with `Role::PartFraction`
//! and `Role::RationalFraction`), and a part is above zero by the rules'
//! verdict on the literal (`Typing::literal_fits`, LUS2039). A
//! number of the integers where a part or a rational is expected is
//! LUS2001 with its conversion named (`luminus_checker_tokens`,
//! `checked.rs`, `conversion_named`).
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
//! of its value, a key (`constant_address`; `operand.rs`, `operand`).
//! The `Frozen` of each, of `text_frozen` and `constant_frozen`, is read
//! by the search where no access answers (`luminus_checker_tokens`, `thawed`).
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

use crate::calls::written::call_written;
use crate::construction::constructors::construct_numbered;
use crate::walk::entries::check_against;
use crate::walk::root::Walking;
use crate::walk::steps::{Step, postpone};
use luminus_abstract_syntax::{Children, Literal, LiteralKind, Node};
use luminus_checker_asking::library::library;
use luminus_checker_asking::operands::Operand;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_asking::woken::fits;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_goals::view::Searching;
use luminus_checker_search::report::{fits_a_word, read};
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{Answered as _, Stop, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ReadsCountKept;
use luminus_rules::{Expected, Fresh, Numeric, Typed, Value, enumerations};
use luminus_structures::natural;

/// A type of the library as a value.
fn library_type(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    node: Node,
    name: Role,
    form: &'static str,
) -> Stopping<Value> {
    let typed = library(check, node, name, form)?;
    Ok(check.typing().value(&typed)?)
}

/// A number at an integer type that computation does not show it fits:
/// one whose sign or width is open, or closed and too narrow. It is
/// `convert(x = n).to` of `fixed_integers.lus`, with `n` the literal at
/// its word, `u64` or `i64` below zero, and the two holes `convert` owes
/// decided as any hole is: by computation, decided arithmetic, a
/// contradiction in scope, or cases on the sign and the width. A hole
/// that fails is LUS2015 at the literal (`luminus_checker_search`, `report.rs`, `reported`). In
/// each copy the sign and the width are closed, and the call computes to
/// the literal of the type (`luminus_rules`, `equation.rs`).
fn converted(
    check: &mut Walking<'_>,
    node: Node,
    expected: Expected,
    negative: bool,
    words: &[u32],
) -> Stopping<Typed> {
    let form = "a number at an integer type";
    // A number no word holds is a value of no integer type: its fit is
    // `Empty`, and where a contradiction gives it the number is no value,
    // as any code no value reaches (`absurd` of the prelude).
    if !fits_a_word(negative, words) {
        let first = luminus_checker_state::checker::unknowns(&mut check.checker).made();
        let built = call_written(
            check,
            node,
            |check| library(check.asking().checker, node, Role::Absurd, form),
            Vec::new(),
        )?;
        fit_holes(&mut check.searching(), first, &["e"], expected);
        return luminus_checker_tokens::call::checked::checked(
            &mut check.tokens(),
            node,
            built,
            expected,
        );
    }
    // The type is read where nothing runs, and written back.
    let reading = check.typing().read_type();
    let word = word_type(check, node, negative, form)?;
    let word = reading.answer(&mut check.typing(), word)?;
    let word = check.checker.rules.writing().written_typed(word)?;
    let at_word = check.typing().as_expected(&word)?;
    let number = luminus_rules::Typing::part_apart(check, |check| {
        Ok::<_, Stop>(
            check
                .typing()
                .number(Fresh::NEW, at_word, negative, words)?,
        )
    })?;
    let function = library(check.asking().checker, node, Role::Convert, form)?;
    let first = luminus_checker_state::checker::unknowns(&mut check.checker).made();
    let to = luminus_checker_tokens::call::checked::field_written(
        check,
        |check| {
            let built = call_written(
                check,
                node,
                |_| Ok(function),
                vec![(Some("x"), Operand::Walked { node, part: number })],
            )?;
            fit_holes(&mut check.searching(), first, &["fits", "under"], expected);
            Ok(built)
        },
        0,
    )?;
    luminus_checker_tokens::call::checked::checked(&mut check.tokens(), node, to, expected)
}

/// The holes a call made since `first` for the binders `names`: the fit
/// of a literal at the type `expected` of it, which LUS2015 names
/// (`luminus_checker_search`, `report.rs`, `reported`).
fn fit_holes(check: &mut Searching<'_, '_>, first: usize, names: &[&str], expected: Expected) {
    let count = luminus_checker_state::checker::unknowns(check.checker).made();
    for index in first..count {
        let entry = luminus_checker_state::checker::unknowns(check.checker)
            .at(index)
            .clone();
        if let luminus_checker_state::unknowns::Purpose::Binder {
            name: Some(name), ..
        } = &entry.role
            && names.contains(&name.as_str())
        {
            let unknown = entry.unknown;
            check.searching.fails_saying(
                unknown,
                luminus_checker_goals::view::Failing::Literal(expected.type_()),
            );
        }
    }
}

/// The word a literal is converted from: `u64`, or `i64` below zero.
fn word_type(
    check: &mut Walking<'_>,
    node: Node,
    negative: bool,
    form: &'static str,
) -> Stopping<Typed> {
    let former = library(check.asking().checker, node, Role::FixedInteger, form)?;
    let subject = check.checker.rules.counting().subject();
    // The constructors of `Sign` and `Width`, numbered as the rules
    // read them (`luminus_rules`, `enumerations.rs`).
    let built = luminus_checker_tokens::call::checked::called(
        check,
        former,
        &subject,
        2,
        |check, parameter| {
            let number = match parameter.position {
                0 if negative => enumerations::Sign::Signed.number(),
                0 => enumerations::Sign::Unsigned.number(),
                _ => enumerations::Width::Bits64.number(),
            };
            construct_numbered(check, node, parameter.expected, number, |_, _| {
                Err(Stop::from(luminus_rules::Wrong::malformed()))
            })
        },
    )?;
    Ok(built)
}

/// A literal, against the type expected of it where one is and the
/// literal takes it.
pub(crate) fn literal(
    check: &mut Walking<'_>,
    node: Node,
    (kind, literal): (LiteralKind, Literal),
    expected: Option<Expected>,
) -> Stopping<Typed> {
    match kind {
        LiteralKind::Number => number(check, node, literal, expected, false),
        LiteralKind::Float => float(check, node, literal, expected),
        LiteralKind::String => string(check, node, literal),
    }
}

/// A number against the type expected of it, or with a type to be
/// found where none is. `forced` says its definition ends: a number
/// whose type is still an unknown is decided.
pub(crate) fn number(
    check: &mut Walking<'_>,
    node: Node,
    literal: Literal,
    expected: Option<Expected>,
    forced: bool,
) -> Stopping<Typed> {
    let expected = match expected {
        Some(expected) => expected,
        None => crate::walk::entries::unknown_expected(check.checker(), node)?,
    };
    let (negative, words) = read(&check.checker, literal);
    // A number waits on the type expected of it, and at an integer
    // type on its sign and its width.
    let waits = match check
        .checker
        .rules
        .converting()
        .waits_on(expected.type_())?
    {
        Some(on) => Some(on),
        None => check.typing().numeric_waits(expected.type_())?,
    };
    if let Some(on) = waits {
        if !forced {
            let step = Step::Check { node, expected };
            return postpone(check, step, Some(expected), on, at_node(node));
        }
        // No integer type is the default: where nothing runs the
        // number is of the numbers the checker reasons with.
        if !check.checker.rules.count_kept().position_here().erased() {
            return Err(check.checker.error_found_by(
                Code::CannotInfer,
                "values.md#literals",
                at_node(node),
                Message::new(
                    "nothing gives the type of this number: no integer type is the default",
                ),
            ));
        }
        if check
            .checker
            .rules
            .converting()
            .waits_on(expected.type_())?
            .is_none()
        {
            return Err(check.checker.error_found_by(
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
        let default = library_type(
            check.checker(),
            node,
            name,
            "a number that nothing gives a type",
        )?;
        fits(
            &mut check.asking(),
            default,
            expected.type_(),
            at_node(node),
        )?;
    }
    match check.checker.rules.converting().numeric(expected.type_())? {
        Numeric::Natural => Ok(check
            .typing()
            .number(Fresh::NEW, expected, negative, &words)?),
        Numeric::Fixed {
            signed: Some(_),
            bits: Some(_),
        } => match check
            .typing()
            .number(Fresh::NEW, expected, negative, &words)
        {
            Err(luminus_rules::Refusal::Wrong(luminus_rules::Wrong::DoesNotFit)) => {
                converted(check, node, expected, negative, &words)
            }
            answer => Ok(answer?),
        },
        Numeric::Integer => {
            let (constructor, field) = luminus_rules::integer_spelling(negative, &words)
                .ok_or(Stop::from(luminus_rules::Wrong::malformed()))?;
            construct_numbered(
                check,
                node,
                expected,
                constructor.number(),
                |check, asked| Ok(check.typing().number(Fresh::NEW, asked, false, &field)?),
            )
        }
        Numeric::Fixed { .. } => converted(check, node, expected, negative, &words),
        Numeric::Part => {
            check
                .typing()
                .literal_fits(expected.type_(), negative, &words)?;
            let typed = fraction_of(check, node, Role::PartFraction)?;
            luminus_checker_tokens::call::checked::checked(
                &mut check.tokens(),
                node,
                typed,
                expected,
            )
        }
        Numeric::Rational => {
            let typed = fraction_of(check, node, Role::RationalFraction)?;
            luminus_checker_tokens::call::checked::checked(
                &mut check.tokens(),
                node,
                typed,
                expected,
            )
        }
        Numeric::Float { double } => float_at(&mut check.tokens(), node, literal, expected, double),
        Numeric::Other => Err(Stop::from(luminus_rules::Wrong::NoNumber)),
    }
}

/// A float literal, `1.5` or `6.02e23`, against the type expected of it;
/// it waits on that type as a number does.
fn float(
    check: &mut Walking<'_>,
    node: Node,
    literal: Literal,
    expected: Option<Expected>,
) -> Stopping<Typed> {
    let expected = match expected {
        Some(expected) => expected,
        None => crate::walk::entries::unknown_expected(check.checker(), node)?,
    };
    if let Some(on) = check
        .checker
        .rules
        .converting()
        .waits_on(expected.type_())?
    {
        let step = Step::Check { node, expected };
        return postpone(check, step, Some(expected), on, at_node(node));
    }
    match check.checker.rules.converting().numeric(expected.type_())? {
        Numeric::Float { double } => float_at(&mut check.tokens(), node, literal, expected, double),
        Numeric::Natural
        | Numeric::Integer
        | Numeric::Fixed { .. }
        | Numeric::Part
        | Numeric::Rational
        | Numeric::Other => Err(check.checker.error_found_by(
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
    check: &mut luminus_checker_tokens::view::Tokens<'_, '_>,
    node: Node,
    literal: Literal,
    expected: Expected,
    double: Option<bool>,
) -> Stopping<Typed> {
    let text: String = check
        .checker
        .here
        .statement()
        .digits(literal)
        .chars()
        .filter(|&character| character != '_')
        .collect();
    let bits = |double: bool| -> Stopping<Vec<u32>> {
        let bits = if double {
            text.parse::<f64>().map(f64::to_bits)
        } else {
            text.parse::<f32>().map(|x| u64::from(x.to_bits()))
        };
        let bits = bits
            .answer()
            .ok_or(Stop::from(luminus_rules::Wrong::malformed()))?;
        Ok(natural::from_word(bits))
    };
    let precision = match luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        expected.type_(),
    )? {
        Some((_, Some(arguments))) if arguments.count() == 1 => {
            check.checker.rules.converting().argument_at(arguments, 0)?
        }
        _ => return Err(Stop::from(luminus_rules::Wrong::malformed())),
    };
    // At a precision that is a key, one literal for each of its values.
    let Some(double) = double else {
        let subject = check.checker.rules.counting().subject();
        let (single, double) = (bits(false)?, bits(true)?);
        let form = "a float at a precision that is a key";
        let function = luminus_checker_asking::library::library(
            check.asking().checker,
            node,
            Role::FloatLiteral,
            form,
        )?;
        let built = luminus_checker_tokens::call::checked::called(
            check,
            function,
            &subject,
            3,
            |check, parameter| match parameter.position {
                0 => Ok::<_, Stop>(luminus_checker_asking::unify::written_back(
                    &mut check.asking(),
                    precision,
                    parameter.expected,
                )?),
                1 => Ok(check
                    .typing()
                    .number(Fresh::NEW, parameter.expected, false, &single)?),
                _ => Ok(check
                    .typing()
                    .number(Fresh::NEW, parameter.expected, false, &double)?),
            },
        )?;
        return luminus_checker_tokens::call::checked::checked(
            &mut check.tokens(),
            node,
            built,
            expected,
        );
    };
    let words = bits(double)?;
    let form = "a float";
    let float = luminus_checker_tokens::call::checked::field_written(
        check,
        |check| {
            let subject = check.checker.rules.counting().subject();
            let function = luminus_checker_asking::library::library(
                check.asking().checker,
                node,
                Role::FromBits,
                form,
            )?;
            luminus_checker_tokens::call::checked::called(
                check,
                function,
                &subject,
                2,
                |check, parameter| match parameter.position {
                    0 => Ok::<_, Stop>(luminus_checker_asking::unify::written_back(
                        &mut check.asking(),
                        precision,
                        parameter.expected,
                    )?),
                    _ => {
                        Ok(check
                            .typing()
                            .number(Fresh::NEW, parameter.expected, false, &words)?)
                    }
                },
            )
        },
        0,
    )?;
    luminus_checker_tokens::call::checked::checked(&mut check.tokens(), node, float, expected)
}

/// A number where a part or a rational is expected (`language/values.md`,
/// Literals, Parts): the member `fraction` of the module of its type at
/// the number and `1`, which computes its one spelling.
fn fraction_of(check: &mut Walking<'_>, node: Node, fraction: Role) -> Stopping<Typed> {
    let form = "a number where a part or a rational is expected";
    let natural = library(check.asking().checker, node, Role::Natural, form)?;
    let natural = check.typing().as_expected(&natural)?;
    let one = luminus_rules::Typing::part_apart(check, |check| {
        Ok::<_, Stop>(check.typing().number(Fresh::NEW, natural, false, &[1])?)
    })?;
    call_written(
        check,
        node,
        |check| {
            luminus_checker_asking::library::library(check.asking().checker, node, fraction, form)
        },
        vec![
            (Some("top"), Operand::Node(node)),
            (Some("bottom"), Operand::Walked { node, part: one }),
        ],
    )
}

/// A list against the type expected of it: one node, its values walked
/// in a loop.
pub(crate) fn list<'s>(
    check: &mut Walking<'s>,
    items: Children<'s>,
    expected: Expected,
) -> Stopping<Typed> {
    let items: Vec<Node> = items.collect();
    let count = items.len();
    let step = check.typing().list(Fresh::NEW, expected, count)?;
    luminus_checker_asking::parts::driven(check, step, |check, position, expected| {
        let asked = luminus_checker_asking::parts::asked(expected)?;
        let began = check.checker.rules.counting().began();
        let typed = check_against(check, items[position], asked)?;
        crate::front::bound_in_front::named(check, items[position], began, typed)
    })
}

/// `[e; n]`: `replicate(n, e)` of the library.
pub(crate) fn repeated(
    check: &mut Walking<'_>,
    node: Node,
    item: Node,
    count: Node,
) -> Stopping<Typed> {
    call_written(
        check,
        node,
        |check| {
            library(
                check.asking().checker,
                node,
                Role::Replicate,
                "a value repeated, `[e; n]`,",
            )
        },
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
    check: &mut Walking<'_>,
    node: Node,
    items: VectorItems,
    expected: Expected,
) -> Stopping<Option<Typed>> {
    let form = "a vector literal";
    if !check.checker.rules.is_vector_type(expected.type_())? {
        return Ok(None);
    }
    let counted =
        luminus_rules::lanes_counted(&mut check.checker.rules.converting(), expected.type_())?
            .ok_or(luminus_rules::Wrong::malformed())?;
    let lanes_expected = check
        .checker
        .rules
        .converting()
        .known_applied(expected.type_())?
        .and_then(|(_, arguments)| arguments.get(2).copied())
        .ok_or(luminus_rules::Wrong::malformed())?;
    let (first, rest, written) = match items {
        VectorItems::Listed(items) => {
            let Some((&first, rest)) = items.split_first() else {
                return Err(no_lanes(&mut check.checker, node, &[]));
            };
            let written = natural::from_word(items.len() as u64);
            (first, rest.to_vec(), Some(written))
        }
        VectorItems::Repeated { item, count } => {
            let natural = library(check.asking().checker, node, Role::Natural, form)?;
            let natural = check.typing().as_expected(&natural)?;
            // The count is read for its value, which the type holds.
            let length = luminus_rules::Typing::aside(check, |check| {
                let length = check_against(check, count, natural)?;
                Ok::<_, Stop>(check.typing().value(&length)?)
            })?;
            let written = match check.checker.rules.converting().closed_natural(length)? {
                Some(written) => Some(written),
                // A count that is not closed is the count of the lanes
                // expected, or no count of lanes.
                None => match luminus_checker_asking::unify::converted(
                    &mut check.asking(),
                    length,
                    counted,
                )? {
                    luminus_rules::Conversion::Equal => None,
                    luminus_rules::Conversion::Apart(_) | luminus_rules::Conversion::Blocked(_) => {
                        return Err(check.checker.error_found_by(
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
        Some(written)
            if check
                .checker
                .rules
                .converting()
                .closed_natural(counted)?
                .as_deref()
                == Some(&written[..]) =>
        {
            lanes_expected
        }
        Some(written) => {
            let found = match natural::to_word(&written) {
                Some(wanted) => luminus_rules::lanes_of_count(
                    &mut check.checker.rules.converting(),
                    expected.type_(),
                    wanted,
                )?,
                None => None,
            };
            match found {
                Some(lanes) => lanes,
                None => return Err(no_lanes(&mut check.checker, node, &written)),
            }
        }
    };
    let lanes_type = check
        .typing()
        .type_of_value(lanes)?
        .ok_or(luminus_rules::Wrong::malformed())?;
    let lanes_type = check.checker.rules.writing().written_typed(lanes_type)?;
    let lanes_type = check.typing().as_expected(&lanes_type)?;
    let lanes = luminus_rules::Typing::part_apart(check, |check| {
        Ok::<_, Stop>(luminus_checker_asking::unify::written_back(
            &mut check.asking(),
            lanes,
            lanes_type,
        )?)
    })?;
    let mut vector = luminus_rules::Typing::part_apart(check, |check| {
        luminus_checker_tokens::call::checked::field_written(
            check,
            |check| {
                call_written(
                    check,
                    node,
                    |check| library(check.asking().checker, node, Role::Splat, form),
                    vec![
                        (Some("lanes"), Operand::Walked { node, part: lanes }),
                        (Some("x"), Operand::Node(first)),
                    ],
                )
            },
            0,
        )
    })?;
    if !rest.is_empty() {
        // Each lane is a `u64`, read where nothing runs and written back.
        let reading = check.typing().read_type();
        let word = word_type(check, node, false, form)?;
        let word = reading.answer(&mut check.typing(), word)?;
        let word = check.checker.rules.writing().written_typed(word)?;
        let at_word = check.typing().as_expected(&word)?;
        for (lane, &item) in rest.iter().enumerate() {
            let index = natural::from_word(lane as u64 + 1);
            let index = luminus_rules::Typing::part_apart(check, |check| {
                Ok::<_, Stop>(check.typing().number(Fresh::NEW, at_word, false, &index)?)
            })?;
            let before = vector;
            vector = luminus_rules::Typing::part_apart(check, |check| {
                luminus_checker_tokens::call::checked::field_written(
                    check,
                    |check| {
                        call_written(
                            check,
                            item,
                            |check| library(check.asking().checker, item, Role::Insert, form),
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
                        )
                    },
                    0,
                )
            })?;
        }
    }
    luminus_checker_tokens::call::checked::checked(&mut check.tokens(), node, vector, expected)
        .map(Some)
}

/// LUS2001: a vector literal of a count no lanes have.
fn no_lanes(check: &mut Checker<'_>, node: Node, count: &[u32]) -> Stop {
    check.error_found_by(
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
/// address (`luminus_checker_tokens`).
fn string<'s>(check: &mut Walking<'s>, node: Node, literal: Literal) -> Stopping<Typed> {
    let bytes = check.checker.here.statement().bytes(literal);
    let name = if check.checker.rules.count_kept().position_here().erased() {
        Role::TextOf
    } else {
        Role::TextAddress
    };
    let function = crate::places::cells::walked(check, node, name)?;
    let telescope = check
        .checker
        .rules
        .converting()
        .telescope(function.type_())?;
    let list = check.checker.rules.converting().parameter(&telescope)?;
    let part = luminus_rules::Typing::part_apart(check, |check| {
        let written = check.checker.rules.writing().written_typed(list)?;
        let expected = check.typing().as_expected(&written)?;
        let count = bytes.len();
        let step = check.typing().list(Fresh::NEW, expected, count)?;
        luminus_checker_asking::parts::driven(check, step, |check, position, expected| {
            let asked = luminus_checker_asking::parts::asked(expected)?;
            let byte = luminus_structures::natural::from_word(u64::from(bytes[position]));
            Ok(check.typing().number(Fresh::NEW, asked, false, &byte)?)
        })
    })?;
    call_written(
        check,
        node,
        |_| Ok(function),
        vec![(Some("bytes"), Operand::Walked { node, part })],
    )
}

/// `.pointer` of a constant: `constant_address` of `memory.lus` at its
/// value, a key, so the address is known when the program is built. The
/// search reads its `Frozen` by its address (`luminus_checker_tokens`).
pub(crate) fn constant_address(
    check: &mut Walking<'_>,
    node: Node,
    value: Node,
) -> Stopping<Typed> {
    call_written(
        check,
        node,
        |check| crate::places::cells::walked(check, node, Role::ConstantAddress),
        vec![(Some("value"), Operand::Node(value))],
    )
}
