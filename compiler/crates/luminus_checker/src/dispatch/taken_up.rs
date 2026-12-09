//! The dispatch on the form of a step taken up (`steps.rs`): a step
//! goes on with the rule of its form where it stood (`Step::go_on`), or
//! walks what it chose at an end (`Step::chosen`), in the place kept for
//! it in front of its statement (`in_its_place`). A step that ends its
//! path writes in front of itself.
//!
//! Time: O(1) beside the rule of the form the step goes on with.

use crate::calls::call::call;
use crate::construction::tuples::tuple_of_its_fields;
use crate::patterns::matches::{match_against, match_on};
use crate::places::operand::project;
use crate::walk::entries::check_against;
use crate::walk::root::Walking;
use crate::walk::steps::{Choice, Step, Taken, drain};
use luminus_abstract_syntax::{FunctionWritten, LiteralKind, Node, PartWithEnds};
use luminus_checker_state::checker::{Stopping, node as at_node};
use luminus_checker_tokens::call::checked::{checked, stand_at};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_tokens::waits::waiting::TokensStep;
use luminus_rules::{Expected, Typed};

/// Walks a step taken up in the place kept for it where it stood, so
/// that what it writes in front stands where its statement stood, in
/// the order of the source: the block of the statement reserved for it
/// (`waiting.rs`, `place_written`). A step that ends its path, a call of a
/// loop or the end of a branch whose ends meet, has nothing after it:
/// what it writes in front stands in front of it, in a block whose value
/// it is (`in_front::body`), as it would stand in front of its
/// statement. Only a step that stood where nothing runs, or where no
/// statement stands, has no place: nothing is written in front of it.
/// The value of the step's term goes in `term_given` where its place
/// knows it (`place_written`).
pub(crate) fn in_its_place<'s>(
    check: &mut Walking<'s>,
    (step, chosen): (Taken<'s>, Option<Choice>),
    place: Option<(Expected, Option<Node>, String)>,
    term_given: &mut Option<luminus_rules::Value>,
) -> Stopping<Typed> {
    let ends = step.ends_its_path();
    // The moves of a request give the token they name, a part apart.
    let apart = matches!(step, Taken::Tokens(TokensStep::Moves(_)));
    let walk = |check: &mut Walking<'s>| match chosen {
        None => step.go_on(check),
        Some(choice) => step.chosen(check, choice),
    };
    match (ends, place) {
        (Some(expected), _) => {
            luminus_checker_tokens::in_front::body(check, (expected, None), walk)
        }
        (None, Some((expected, node, text))) => {
            luminus_checker_tokens::waits::waiting::place_written(
                check,
                (expected, node, &text, apart),
                term_given,
                walk,
            )
        }
        (None, None) => crate::front::bound_in_front::closed(check, walk),
    }
}

impl<'s> Step<'s> {
    /// Walks what the step chose at an end (`Chosen`): the rule of its
    /// form, which does not wait on the type it waited on.
    fn chosen(self, check: &mut Walking<'s>, choice: Choice) -> Stopping<Typed> {
        let statement = check.checker.here.statement();
        match (self, choice) {
            (Self::Check { node, expected }, Choice::OwnTuple) => {
                let entries = statement
                    .expression(node)
                    .tuple()
                    .ok_or(luminus_rules::Wrong::malformed())?;
                let typed = tuple_of_its_fields(check, node, entries)?;
                checked(&mut check.tokens(), node, typed, expected)
            }
            (Self::Check { node, expected }, Choice::Lambda) => {
                let (parameters, body) = match statement.expression(node).function() {
                    Some(FunctionWritten::Lambda { parameters, body }) => (parameters, body),
                    Some(FunctionWritten::Function { .. } | FunctionWritten::Type { .. })
                    | None => {
                        return Err(luminus_rules::Wrong::malformed().into());
                    }
                };
                crate::definitions::lifted::walked_lambda(check, node, parameters, body, expected)
            }
            (Self::Check { node, expected }, Choice::Number) => {
                let (kind, token) = statement
                    .expression(node)
                    .literal()
                    .ok_or(luminus_rules::Wrong::malformed())?;
                match kind {
                    LiteralKind::Number => {}
                    LiteralKind::Float | LiteralKind::String => {
                        return Err(luminus_rules::Wrong::malformed().into());
                    }
                }
                crate::operators::literals::number(check, node, token, Some(expected), true)
            }
            (
                Self::Operate {
                    node,
                    spelling,
                    operated,
                    operands,
                    expected,
                },
                Choice::Operate,
            ) => {
                let typed = crate::operators::waiting::taken_up(
                    check, node, spelling, operated, operands, true,
                )?;
                checked(&mut check.tokens(), node, typed, expected)
            }
            (Self::Check { node, expected }, Choice::Motive) => {
                let (scrutinee, branches) = match statement.expression(node).part_with_ends() {
                    Some(PartWithEnds::Match {
                        scrutinee,
                        branches,
                    }) => (scrutinee, branches),
                    Some(PartWithEnds::Block { .. } | PartWithEnds::Loop { .. }) | None => {
                        return Err(luminus_rules::Wrong::malformed().into());
                    }
                };
                match_against(check, node, (scrutinee, branches), expected)
            }
            _ => Err(luminus_rules::Wrong::malformed().into()),
        }
    }

    /// Goes on with the step: its part, of the type it finds where it
    /// was given none.
    fn go_on(self, check: &mut Walking<'s>) -> Stopping<Typed> {
        match self {
            Self::Check { node, expected } => Ok(check_against(check, node, expected)?),
            Self::Type {
                node,
                part,
                expected,
            } => checked(&mut check.tokens(), node, part, expected),
            Self::Word {
                node,
                word,
                expected,
            } => match crate::operators::operation::read_as_number(check, node, word, expected)? {
                Ok(read) => Ok(read),
                Err(word) => {
                    stand_at(check.tokens().checker, at_node(node));
                    checked(&mut check.tokens(), node, word, expected)
                }
            },
            Self::Project {
                value,
                subject,
                name,
            } => project(check, value, subject, name),
            Self::Decide { node, proposition } => {
                crate::operators::decide::decided_of(check, node, proposition)
            }
            // A part of its own, as the read of a path is where it is
            // walked (`entries.rs`, `infer`).
            Self::Path { node, value, rest } => luminus_rules::Typing::part(check, |check| {
                crate::places::place::read_from_value(check, node, value, rest)
            }),
            Self::Call {
                node,
                function,
                subject,
                entries,
            } => call(check, node, function, subject, (entries, None)),
            Self::Match {
                node,
                scrutinee,
                branches,
                value,
                expected,
                part: false,
            } => match_on(check, node, scrutinee, branches, value, expected),
            Self::Match {
                node,
                scrutinee,
                branches,
                value,
                expected,
                part: true,
            } => crate::patterns::matches::part_taken_up(
                check,
                node,
                (scrutinee, branches),
                value,
                expected,
            ),
            Self::Meet {
                node,
                given,
                expected,
            } => crate::meetings::decision::give(check, node, given, expected),
            Self::Leaves {
                node,
                leaves,
                expected,
            } => crate::meetings::meeting::left(check, node, leaves, expected),
            Self::Turn {
                node,
                head,
                path,
                entries,
                expected,
            } => crate::loops::calls::turned(check, node, (head, path, Some(entries)), expected),
            Self::Jump {
                node,
                join,
                written,
                carried,
                entries,
                expected,
            } => crate::loops::jumps::jump_taken_up(
                check,
                node,
                (join, &written, &carried),
                entries,
                expected,
            ),
            // The parts reserved for the tokens the environment holds
            // woke with the end: they are walked first, so the search of
            // the end reads each token where its part stands, whatever
            // the order what woke is taken up in.
            Self::End { node, expected } => {
                drain(check)?;
                crate::blocks::block::block_value(check, node, None, Some(expected))
            }
            Self::Operate {
                node,
                spelling,
                operated,
                operands,
                expected,
            } => {
                let typed = crate::operators::waiting::taken_up(
                    check, node, spelling, operated, operands, false,
                )?;
                checked(&mut check.tokens(), node, typed, expected)
            }
        }
    }
}

impl<'s> Taken<'s> {
    fn chosen(self, check: &mut Walking<'s>, choice: Choice) -> Stopping<Typed> {
        match self {
            Self::Walk(step) => step.chosen(check, choice),
            Self::Tokens(_) => Err(luminus_rules::Wrong::malformed().into()),
        }
    }

    fn go_on(self, check: &mut Walking<'s>) -> Stopping<Typed> {
        match self {
            Self::Walk(step) => step.go_on(check),
            Self::Tokens(step) => step.go_on(&mut check.tokens()),
        }
    }
}
