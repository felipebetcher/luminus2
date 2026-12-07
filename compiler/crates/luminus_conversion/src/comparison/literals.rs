//! A pair one of whose values is a number in binary or a list
//! (`numbers.rs`), and an `Array(T, n)` against a `List` of `Content(T)`.
//!
//! Two closed numbers are one where their words are. Otherwise the
//! lesser of the two closed parts is dropped from both, which is
//! taking `.Successor` off both that many times, and what is left
//! is compared: so `k + x` against `j + y` costs the words of `k`
//! and `j`. Two lists are compared value by value, and a list
//! against a value written with a constructor as that constructor.
//!
//! Time: O(the words of the two closed parts) for two numbers, and one
//! turn for each pair of values of two lists.
//!
//! tidy(as_it_stands): the machine of conversion: a step of a comparison or of a decider's reading:
//! an unknown it meets is noted (`Readings::met`), and the one maker of "apart" or of a refutation
//! answers blocked where its reading met one (`different_after`, `Failure::refuted`)

use crate::arithmetic::number_layers::Cancelled;
use crate::comparison::machine::Answer;
use crate::comparison::stack::Mode;
use crate::comparison::stack::Rest;
use crate::comparison::stack::Step;
use crate::comparison::undecided::Conversion;
use crate::comparison::undecided::Difference;
use crate::layer::Converting;
use crate::rules_only::KnownForRules;
use crate::value::{ListItems, LiteralNode, Value};
use luminus_terms::Known;
use luminus_values::value::ValueForm;
use luminus_work::run::Wrong;

impl<'s> Converting<'_, 's> {
    /// A pair one of whose values is a number in binary or a list
    /// (`numbers.rs`); none where the pair is compared as any other.
    ///
    /// Two closed numbers are one where their words are. Otherwise the
    /// lesser of the two closed parts is dropped from both, which is
    /// taking `.Successor` off both that many times, and what is left
    /// is compared: so `k + x` against `j + y` costs the words of `k`
    /// and `j`. Two lists are compared value by value, and a list
    /// against a value written with a constructor as that constructor.
    pub(super) fn compare_literals<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Option<Step<A>>> {
        let node = |check: &Self, value: Value| match value.as_it_stands() {
            ValueForm::Literal(literal) => Some(check.machine.region()[literal]),
            ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::Rigid(_)
            | ValueForm::Constructed(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_) => None,
        };
        let pair = |left, right| Step::Pair {
            before: Conversion::Equal,
            left,
            right,
            mode,
            keeps: false,
        };
        let (left_node, right_node) = (node(self, left), node(self, right));
        if !self.is_natural_literal(left) && !self.is_natural_literal(right) {
            return Ok(match (left_node, right_node) {
                (
                    Some(LiteralNode::Word {
                        negative: left_negative,
                        magnitude: left_magnitude,
                        ..
                    }),
                    Some(LiteralNode::Word {
                        negative: right_negative,
                        magnitude: right_magnitude,
                        ..
                    }),
                ) => {
                    let same = left_negative == right_negative
                        && *self.machine.region().words(left_magnitude)
                            == *self.machine.region().words(right_magnitude);
                    Some(Step::Answer(self.equal_if(same)))
                }
                (
                    Some(LiteralNode::List {
                        items: ListItems::Each(left_items),
                        ..
                    }),
                    Some(LiteralNode::List {
                        items: ListItems::Each(right_items),
                        ..
                    }),
                ) => Some(if left_items.count() == right_items.count() {
                    self.compare_calls(rests, left_items, right_items, mode, None)?
                } else {
                    Step::Answer(self.different())
                }),
                // One item repeated as many times on each side is that
                // item on each side; any other pair with a repeat is
                // compared a copy at a time.
                (
                    Some(LiteralNode::List {
                        items:
                            ListItems::Repeated {
                                item: left_item,
                                count: left_count,
                            },
                        ..
                    }),
                    Some(LiteralNode::List {
                        items:
                            ListItems::Repeated {
                                item: right_item,
                                count: right_count,
                            },
                        ..
                    }),
                ) if *self.machine.region().words(left_count)
                    == *self.machine.region().words(right_count) =>
                {
                    let (left_items, right_items) = Ok::<_, Wrong>((
                        self.machine.run_of(&[left_item]),
                        self.machine.run_of(&[right_item]),
                    ))?;
                    Some(self.compare_calls(rests, left_items, right_items, mode, None)?)
                }
                (Some(LiteralNode::List { .. }), Some(LiteralNode::List { .. })) => Some(pair(
                    self.machine.constructor_form(self.writer, left)?,
                    self.machine.constructor_form(self.writer, right)?,
                )),
                (Some(LiteralNode::List { .. }), None)
                    if right
                        .as_it_stands()
                        .constructor_applied(self.machine.region())
                        .is_some() =>
                {
                    Some(pair(
                        self.machine.constructor_form(self.writer, left)?,
                        right,
                    ))
                }
                (None, Some(LiteralNode::List { .. }))
                    if left
                        .as_it_stands()
                        .constructor_applied(self.machine.region())
                        .is_some() =>
                {
                    Some(pair(
                        left,
                        self.machine.constructor_form(self.writer, right)?,
                    ))
                }
                _ => None,
            });
        }
        let Some(cancelled) = self.cancelled(left, right)? else {
            return Ok(None);
        };
        // What is left of two closed numbers, or of a closed number
        // against more than a value: zero is never more than anything.
        let Some(Cancelled {
            one,
            other,
            left: left_now,
            right: right_now,
            dropped,
        }) = cancelled
        else {
            return Ok(Some(Step::Answer(self.different())));
        };
        // A value that waits against a number above it, with nothing
        // dropped and no unknown to solve, is another value.
        let waits = |check: &Self, value: Value| {
            value.as_it_stands().literal().is_none() && check.machine.flexible(value).is_none()
        };
        Ok(Some(
            if !dropped
                && ((waits(self, left_now) && !other.closed().is_empty())
                    || (waits(self, right_now) && !one.closed().is_empty())
                    || (waits(self, left_now) && other.rest().is_none())
                    || (waits(self, right_now) && one.rest().is_none()))
            {
                Step::Answer(self.different())
            } else {
                pair(left_now, right_now)
            },
        ))
    }

    /// An `Array(T, n)` against a `List` of `Content(T)`, where the
    /// first is to fit the second (`language/memory.md`, Arrays): the
    /// pair of the two element types, or the `Content(T)` a run that
    /// has unknowns writes where the list is of an unknown. None where
    /// the two are no such pair.
    pub(super) fn array_as_cells<A: Difference>(
        &mut self,
        array: crate::value::RigidNode,
        list: crate::value::RigidNode,
        mode: Mode,
    ) -> Answer<Option<Step<A>>> {
        let is_array = matches!(
            self.known_name(array.global()),
            Some(Known::Former {
                table: Some(luminus_terms::Table::Array),
                ..
            })
        );
        if !is_array || self.known_name(list.global()) != Some(Known::List) {
            return Ok(None);
        }
        let (Some(array_given), Some(list_given)) = (array.arguments(), list.arguments()) else {
            return Ok(None);
        };
        if array_given.count() != 2 || list_given.count() != 1 {
            return Ok(None);
        }
        let held = self
            .machine
            .region()
            .argument(array_given, 0)
            .ok_or(Wrong::malformed())?;
        let of = self
            .machine
            .region()
            .argument(list_given, 0)
            .ok_or(Wrong::malformed())?;
        let of = self.machine.force(self.writer, of)?;
        let content = if self.machine.flexible(of).is_some() {
            match self.library_applied(
                luminus_work::stated::StatedRow::Alone(Known::Content),
                Known::Content,
                &[held],
            )? {
                Some(content) => content,
                None => return Ok(None),
            }
        } else {
            let read = self.weak_head(of)?.as_it_stands();
            match self
                .known_member_of(read)?
                .map(|(known, _, given)| (known, given))
            {
                Some((Known::Content, given)) if given.len() == 1 => {
                    return Ok(Some(Step::Pair {
                        before: Conversion::Equal,
                        left: held,
                        right: given[0],
                        mode,
                        keeps: false,
                    }));
                }
                _ => return Ok(None),
            }
        };
        Ok(Some(Step::Pair {
            before: Conversion::Equal,
            left: content,
            right: of,
            mode,
            keeps: false,
        }))
    }
}
