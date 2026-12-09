//! A pair one of whose values is a number in binary or a list
//! (`numbers.rs`), and an `Array(T, n)` against a `List` of `Content(T)`.
//!
//! A literal is its value, however many nodes hold it: two literals of
//! one kind are compared by their values in every mode, as written too,
//! as Lean's kernel compares two (`src/kernel/expr_eq_fn.cpp`, `apply`,
//! `lit_value(a) == lit_value(b)`). Two closed numbers are one where their words
//! are; two lists of different lengths are apart, and two of one length
//! are compared value by value, a repeat by its one value, so two
//! repeats cost their values and never their count (`language/README.md`,
//! What is trusted: a repeat of a closed count read by its count).
//! Otherwise the lesser of the two closed parts is dropped from both,
//! which is taking `.Successor` off both that many times, and what is
//! left is compared: so `k + x` against `j + y` costs the words of `k`
//! and `j`. A list against a value written with a constructor is
//! compared as that constructor.
//!
//! Time: O(the words of the two closed parts) for two numbers, and one
//! turn for each pair of values of two lists, one for two repeats.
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
use luminus_rules_block_in_work::run::Wrong;
use luminus_structures::natural;
use luminus_terms::Known;

impl<'s> Converting<'_, 's> {
    /// A pair one of whose values is a number in binary or a list
    /// (`numbers.rs`); none where the pair is compared as any other.
    ///
    /// Two literals of one kind are compared by their values first, in
    /// every mode (`literals_alike`). As written nothing more is tried.
    /// Otherwise the lesser of two closed parts is dropped from both,
    /// which is taking `.Successor` off both that many times, and what
    /// is left is compared: so `k + x` against `j + y` costs the words of
    /// `k` and `j`. A list against a value written with a constructor is
    /// compared as that constructor.
    pub(super) fn compare_literals<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Option<Step<A>>> {
        let node = |check: &Self, value: Value| {
            value
                .as_it_stands()
                .literal()
                .map(|literal| check.machine.region()[literal])
        };
        let pair = |left, right| Step::Pair {
            before: Conversion::Equal,
            left,
            right,
            mode,
            keeps: false,
        };
        let (left_node, right_node) = (node(self, left), node(self, right));
        if let (Some(one), Some(other)) = (left_node, right_node)
            && let Some(step) = self.literals_alike(rests, one, other, mode)?
        {
            return Ok(Some(step));
        }
        if mode == Mode::AsWritten {
            return Ok(None);
        }
        if !self.is_natural_literal(left) && !self.is_natural_literal(right) {
            return Ok(match (left_node, right_node) {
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

    /// Two literals of one kind, by their values: a literal is its value,
    /// however many nodes hold it, so this opens nothing and is a
    /// comparison as written too (`machine.rs`, the order of work, 2). Two closed
    /// numbers are one where their words are; `k + x` and `k + y` where
    /// `x` and `y` are. Two lists of different lengths are apart; two of
    /// one length are compared value by value, a list that repeats one
    /// value by that value, so two repeats cost their values and never
    /// their count. None for two of different kinds, and for `k + x`
    /// against `j + y` with `j` and `k` apart, which the arithmetic
    /// takes. O(the words of the numbers) beside the pairs it asks, and
    /// for a list of each value against a repeat, a run of that many.
    fn literals_alike<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: LiteralNode,
        right: LiteralNode,
        mode: Mode,
    ) -> Answer<Option<Step<A>>> {
        let region = self.machine.region();
        Ok(Some(match (left, right) {
            (
                LiteralNode::Natural {
                    magnitude: left, ..
                },
                LiteralNode::Natural {
                    magnitude: right, ..
                },
            ) => Step::Answer(self.equal_if(*region.words(left) == *region.words(right))),
            (
                LiteralNode::Word {
                    negative: left_negative,
                    magnitude: left,
                    ..
                },
                LiteralNode::Word {
                    negative: right_negative,
                    magnitude: right,
                    ..
                },
            ) => Step::Answer(self.equal_if(
                left_negative == right_negative && *region.words(left) == *region.words(right),
            )),
            (
                LiteralNode::Offset {
                    by: left_by,
                    rest: left,
                    ..
                },
                LiteralNode::Offset {
                    by: right_by,
                    rest: right,
                    ..
                },
            ) if *region.words(left_by) == *region.words(right_by) => Step::Pair {
                before: Conversion::Equal,
                left,
                right,
                mode,
                keeps: false,
            },
            (LiteralNode::List { items: left, .. }, LiteralNode::List { items: right, .. }) => {
                let length = |items: ListItems| match items {
                    ListItems::Each(each) => match each.count() {
                        0 => Vec::new(),
                        count => vec![count],
                    },
                    ListItems::Repeated { count, .. } => region.words(count).to_vec(),
                };
                let (left_length, right_length) = (length(left), length(right));
                if natural::compare(&left_length, &right_length) != std::cmp::Ordering::Equal {
                    return Ok(Some(Step::Answer(self.different())));
                }
                let (left, right) = match (left, right) {
                    (ListItems::Each(left), ListItems::Each(right)) => (left, right),
                    (
                        ListItems::Repeated { item: left, .. },
                        ListItems::Repeated { item: right, .. },
                    ) => (self.machine.run_of(&[left]), self.machine.run_of(&[right])),
                    (ListItems::Each(each), ListItems::Repeated { item, .. }) => {
                        let copies = vec![item; each.count() as usize];
                        (each, self.machine.run_of(&copies))
                    }
                    (ListItems::Repeated { item, .. }, ListItems::Each(each)) => {
                        let copies = vec![item; each.count() as usize];
                        (self.machine.run_of(&copies), each)
                    }
                };
                self.compare_calls(rests, left, right, mode, None)?
            }
            _ => return Ok(None),
        }))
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
                luminus_rules_block_in_work::stated::StatedRow::Alone(Known::Content),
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
