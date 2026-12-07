//! The error of a failure, where the hole stands (`reported`): the
//! decider's code and message, the error of the operation that owes the
//! goal where the checker computes it (LUS2029), or the error a part said
//! for a hole it left to the stages (`Failing`), as LUS2015 of a literal
//! that does not fit its type (`language/values.md`, Literals).
//!
//! Time: O(1) beside the message, which prints the values it names; the
//! range of a literal's type O(its bits). Space: the message.

use luminus_checker_state::checker::Checker;
use luminus_rules::HoldsConverting;

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_rules::terms::Unknown;
use luminus_rules::{Numeric, Value};

use crate::answer::Failure;
use crate::view::Searching;
use luminus_checker_state::checker::{Stop, node as at_node};
use luminus_names::names::{At, Place};
use luminus_reduced::{Literal, Node};
use luminus_structures::natural;

/// The error of a failure, where the hole stands. Where the checker
/// computes the part that owes a goal of arithmetic or of equality, the
/// part is stuck at the operation that owes it, and that is the one error
/// (`language/values.md`, Computing): LUS2029 and not the code of the
/// hole.
pub(crate) fn reported(
    check: &mut Searching<'_, '_>,
    hole: Unknown,
    at: Place,
    failure: Failure,
) -> luminus_checker_state::checker::Stop {
    let (code, section, message) = match failure {
        Failure::Refuted(refutation) => refutation.reported(check.checker),
        Failure::Stopped(budget) => (
            Code::BudgetPassed,
            "errors.md#limits",
            luminus_checker_state::checker::passed("the search for this goal", budget),
        ),
    };
    let entry = luminus_checker_state::checker::unknowns(check.checker).get(hole);
    let computed = entry.is_some_and(|entry| entry.computed);
    // A binder a call leaves out stands where the call is written.
    let of_call = entry.is_some_and(|entry| {
        matches!(
            entry.role,
            luminus_checker_state::unknowns::Purpose::Binder { .. }
        )
    });
    // What an operation owes is a goal of arithmetic or of equality.
    let owed = matches!(
        code,
        Code::ArithmeticHoleFails
            | Code::ArithmeticHoleNotDecided
            | Code::DepthNotBelowLevel
            | Code::EqualityHoleFails
    );
    // A hole a part left to the stages says the part's error.
    match check.searching.logs.hole_fails.get(&hole).cloned() {
        Some(Failing::Cast(found, expected, section)) => {
            return luminus_checker_report::printer::mismatch(
                check.checker,
                found,
                expected,
                section,
                at,
            );
        }
        Some(Failing::Literal(type_)) => {
            // The literal is said where the walk stands in its statement.
            if let Some(node) = check.checker.here.node_in_work(at)
                && let Some(token) = check
                    .checker
                    .here
                    .statement()
                    .expression(node)
                    .literal()
                    .and_then(|(kind, token)| match kind {
                        luminus_reduced::LiteralKind::Number => Some(token),
                        luminus_reduced::LiteralKind::Float
                        | luminus_reduced::LiteralKind::String => None,
                    })
            {
                return crate::report::does_not_fit(check, node, token, type_, message);
            }
        }
        Some(Failing::Said(code, section, said)) => {
            return check.checker.error_found_by(code, section, at, said);
        }
        None => {}
    }
    if computed && owed {
        let written = check.checker.here.written(at);
        let call = match written.at {
            At::Node(node) if of_call => Some(luminus_checker_report::written::text(
                written.statement,
                node,
            )),
            At::Text(_) | At::Node(_) | At::First(_) | At::Before(_) => None,
        };
        let diagnostic = luminus_checker_report::usage::stuck(
            check.checker,
            at,
            "the checker computes this, and it is stuck at {name}: what the operation owes does not hold",
            luminus_checker_report::usage::Stopped::Operation(call),
        );
        check.checker.said.say(diagnostic);
        return luminus_checker_state::checker::Stop::Reported;
    }
    check.checker.error_found_by(code, section, at, message)
}

/// What a hole that a part left to the stages says where its decider
/// fails: the part's own error, in place of the decider's, since the
/// part stood for it while the hole waited.
#[derive(Clone)]
pub enum Failing {
    /// The fit of a literal at the type expected of it, whether or not
    /// the checker computes it (`luminus_checker`, `literals.rs`, `converted`): LUS2015.
    Literal(Value),
    /// The proof of a cast between two types, found and expected
    /// (`luminus_checker_tokens`, `proof_casts.rs`, `waiting_proof`): LUS2001 of them,
    /// in the section of the rule that asked the cast
    /// (`luminus_checker_state`, `CheckAsked`), Equal types where none
    /// of its own did.
    Cast(Value, Value, &'static str),
    /// What the part says, with the section of its rule (`luminus_checker`, `rows.rs`, the
    /// proof a `match` on a class of a quotient owes).
    Said(Code, &'static str, Message),
}

/// The sign and the words of a number as written.
pub fn read(check: &Checker<'_>, literal: Literal) -> (bool, Vec<u32>) {
    check.here.statement().number(literal)
}

/// LUS2015: a literal whose fit failed (`language/values.md`, Literals).
/// At a type of a closed sign and width the message names the type and
/// its range; at another it is what the hole read, `failed`.
// tidy(drops_error): the words of LUS2015: a type whose numbers wait is not named with its range
fn does_not_fit(
    check: &mut Searching<'_, '_>,
    node: Node,
    written: Literal,
    type_: Value,
    failed: Message,
) -> Stop {
    let literal = check.checker.here.statement().digits(written).to_owned();
    let closed = match check.checker.rules.converting().numeric(type_) {
        Ok(Numeric::Fixed {
            signed: Some(signed),
            bits: Some(bits),
        }) => Some((signed, bits)),
        _ => None,
    };
    let Some((signed, bits)) = closed else {
        let type_ = luminus_checker_report::printer::printed(check.checker, type_);
        let (negative, words) = read(check.checker, written);
        if !fits_a_word(negative, &words) {
            return check.checker.error(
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
            .checker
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
    let type_ = luminus_checker_report::printer::printed(check.checker, type_);
    check.checker.error(
        Code::IntegerLiteralDoesNotFit,
        at_node(node),
        Message::new("`{literal}` is no value of `{type}`, whose values are {lowest} to {highest}")
            .with("literal", Named::Text(literal))
            .with("type", Named::Text(type_))
            .with("lowest", Named::Text(lowest))
            .with("highest", Named::Text(highest)),
    )
}

/// Whether a number is a value of `u64`, or of `i64` below zero: of
/// some integer type.
pub fn fits_a_word(negative: bool, words: &[u32]) -> bool {
    if negative {
        natural::difference(words, &[1]).is_some_and(|below| natural::bits(&below) < 64)
    } else {
        natural::bits(words) <= 64
    }
}
