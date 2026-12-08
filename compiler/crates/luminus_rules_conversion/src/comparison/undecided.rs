//! What conversion could not decide, the one place it is handed to
//! whoever runs the rules, and where two values differ.
//!
//! Conversion answers equal, apart or blocked, and calls no one
//! (`machine.rs`). **Blocked** is the list of the pairs it could not
//! decide (`Undecided`), each with the unknown not solved yet that it
//! waits on: a value headed by that unknown against the other value, as
//! the comparison met them, or a pair whose difference read the unknown
//! where it needed its value. Every other part of the comparison was
//! found equal, so the two values convert exactly where every pair does:
//! whoever goes on from a blocked answer compares the pairs and never
//! the two values again. Conversion goes on past a pair it cannot decide,
//! so a pair that is apart whatever is solved makes the answer apart,
//! whatever the order of the pairs. Agda does the same: a comparison it
//! cannot decide is postponed as a constraint blocked on the
//! metavariables it met, and the comparison goes on (`blockOnError`,
//! `catchConstraint`, `TypeChecking/Conversion.hs`; `Blocker`,
//! `Syntax/Internal/Blockers.hs`). Lean's `Exception.isDefEqStuck`
//! (`Meta/Basic.lean`) stops at the first instead, which would make
//! "not yet" or "no" follow the order of the pairs. A pair is kept with
//! how it was asked: whether its left side is to fit the right, and
//! whether levels were set aside.
//!
//! **Apart** says only that the two differ (`No`). It holds no pair,
//! and a comparison that answers it has caused nothing to be solved.
//!
//! **Where two values differ** is another question, asked by whoever
//! needs more than the answer: a part that meets a type it does not fit
//! asks the pairs its comparison leaves blocked beside the pairs apart,
//! to solve the unknowns the comparison fixes before it casts along
//! those apart (`Check::blocked_beside`). It is the same comparison,
//! which goes on past every pair apart, so which pairs it gives does not
//! follow their order. What an answer that two values differ holds is a
//! type parameter of the answer (`Difference`): conversion's holds
//! nothing and ends at the first pair apart, the question's holds the
//! pairs and goes on. So the two are one text; an alternative the
//! comparison tries and passes over drops the pairs with its answer; a
//! question asked inside the comparison, as the match of a rule of
//! computation, is conversion's by its type; and a caller that asks only
//! the answer pays nothing for the question, since which of the two a
//! comparison is is fixed where it is compiled.
//!
//! **Who goes on from a blocked answer.** A rule (`call.rs`) answers its
//! driver that a step waits (`Waiting`): the pairs and the two types it
//! compared, with what it was given held and not taken. A step that
//! compares one part answers `Next`, the step after it or that it waits;
//! a rule of several steps has a variant that waits among its steps. The
//! driver solves what it can from the pairs; then the rules ask the
//! pairs again (`pairs_again`) and the rule goes on from that step
//! (`GoesOn::go_on`), where a pair apart is refused from the one place a
//! fit is (`Check::fitted_after`) and the rule says what that comes to
//! (`GoesOn::refused`): the refusal, or, for the rule of a part found
//! where a type is asked, the part given back for whoever casts. Where
//! pairs are still blocked, the comparison is owed (`owed.rs`): the walk
//! goes on, and the block stands only once conversion finds it equal. A
//! question that is no rule, as a fit the checker asks or the proposer's
//! application of values, answers each comparison it left blocked
//! beside its answer (`Fitted`), and its asker goes on from them the
//! same way. No one is handed a blocked answer to solve, and no one
//! tells the rules what came of one: conversion calls no one, and
//! neither does any rule.
//!
//! The pairs hold values of the check, so they are kept in its region
//! (`Region::blocked`), a pair or two lists joined in each node, and a
//! blocked answer names its node by its index: an answer is copied, and
//! conversion pays nothing for the pairs where it answers equal or
//! apart. Joining two blocked answers is one node, and reading the pairs
//! of one is O(its nodes). An attempt given up takes its nodes back with
//! its values.

use crate::comparison::readings::No;
use crate::layer::Converting;
use crate::value::Value;
use luminus_rules_block_in_work::run::Differ;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_terms::Read as _;
use luminus_terms::Unknown;
use std::fmt::Debug;

/// A pair conversion could not decide: it waits on `on`, an unknown not
/// solved where the pair was made, since conversion reads an unknown
/// through a forced value. Only conversion makes one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Undecided {
    pub left: Value,
    pub right: Value,
    on: Unknown,
    /// Which side is headed by `on`, where one is.
    headed: Option<Side>,
    pub fit: bool,
    pub levels_aside: bool,
}

/// A side of a pair.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Side {
    Left,
    Right,
}

impl Undecided {
    pub(super) fn new(
        left: Value,
        right: Value,
        on: Unknown,
        headed: Option<Side>,
        fit: bool,
        levels_aside: bool,
    ) -> Self {
        Self {
            left,
            right,
            on,
            headed,
            fit,
            levels_aside,
        }
    }

    /// The unknown the pair waits on.
    pub fn on(&self) -> Unknown {
        self.on
    }

    /// The two values, as the comparison met them.
    pub fn sides(&self) -> (Value, Value) {
        (self.left, self.right)
    }

    /// The unknown at the head of a side, that side, and the other:
    /// where it fits the other, it is solved by it. None where the pair
    /// read the unknown inside a value and no side is headed by it.
    pub fn headed(&self) -> Option<(Unknown, Value, Value)> {
        match self.headed? {
            Side::Left => Some((self.on, self.left, self.right)),
            Side::Right => Some((self.on, self.right, self.left)),
        }
    }
}

/// What a blocked comparison could not decide, one pair or more: its
/// node in the region of the check (`Check::blocked_pairs`). Only
/// conversion makes one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Blocked {
    /// The index of the node, which names any node the list can hold.
    node: usize,
    of: std::marker::PhantomData<Unknown>,
}

/// What an answer that two values differ holds, which says how a
/// comparison of several pairs that must all hold joins their answers:
/// conversion's holds nothing and ends at the first pair apart (`No`);
/// the question of where two values differ holds the pairs blocked
/// beside and goes on past every pair apart (`Beside`).
pub trait Difference: Copy {
    /// Whether a comparison goes on past a pair apart.
    const GOES_ON: bool;

    /// That the two differ, as conversion found it.
    fn made(no: No) -> Self;

    /// The pairs it holds blocked beside the difference.
    fn beside(self) -> Option<Blocked>;

    /// The same difference, holding these pairs beside it.
    #[must_use]
    fn holding(self, beside: Option<Blocked>) -> Self;
}

impl Difference for No {
    const GOES_ON: bool = false;

    fn made(no: No) -> Self {
        no
    }

    fn beside(self) -> Option<Blocked> {
        None
    }

    fn holding(self, _: Option<Blocked>) -> Self {
        self
    }
}

/// That two values differ, with the pairs the comparison left blocked
/// beside where they differ, past every pair apart: what the question
/// of where two values differ answers (`Check::blocked_beside`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Beside {
    blocked: Option<Blocked>,
}

impl Difference for Beside {
    const GOES_ON: bool = true;

    fn made(_: No) -> Self {
        Self { blocked: None }
    }

    fn beside(self) -> Option<Blocked> {
        self.blocked
    }

    fn holding(self, beside: Option<Blocked>) -> Self {
        Self { blocked: beside }
    }
}

/// A node of what conversion left blocked: a pair, or the pairs of two
/// nodes, the first's first.
#[derive(Clone, Copy, Debug)]
pub(crate) enum BlockedNode {
    Pair(Undecided),
    Both(usize, usize),
}

/// A comparison of a type found with a type expected, which a rule that
/// asks a part at a type, or a question that compares one, answers with
/// what conversion left blocked (`Waiting`, `Fitted`), so that whoever
/// can wait keeps it. Only the rules make one (`comparison_to_fit`,
/// `comparison_to_be_one`, which the layers above reach through
/// `UndecidedForRules`), and nothing changes one: it holds the
/// refinement in force and the attempt where it was asked, where alone
/// its answer holds, so it is answered only where that refinement is in
/// force and asked again under it (`Check::where_asked`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Comparison {
    found: Value,
    expected: Value,
    refined: Option<crate::value::Refinement>,
    /// The attempt it was asked in (`Attempts`).
    attempt: u32,
    /// Whether the found type is to fit the expected one, as a part fits
    /// the type asked of it; the two are to be one where not.
    fit: bool,
}

impl Comparison {
    /// The type found.
    #[must_use]
    pub fn found(&self) -> Value {
        self.found
    }

    /// The type expected.
    #[must_use]
    pub fn expected(&self) -> Value {
        self.expected
    }

    pub fn refined(&self) -> Option<crate::value::Refinement> {
        self.refined
    }

    pub fn attempt(&self) -> u32 {
        self.attempt
    }

    pub fn fit(&self) -> bool {
        self.fit
    }
}

impl<'s> Converting<'_, 's> {
    /// The pair, waiting on another unknown, which whoever tried to solve
    /// it found it waits on; as it was where that one is solved already.
    /// So a pair waits only on an unknown not solved, and whoever keeps
    /// it asks it again only once one is solved. No side is headed by
    /// that other unknown, so the pair is no longer one to solve by its
    /// head: it is asked again.
    #[must_use]
    pub fn waiting_on(&self, pair: Undecided, on: Unknown) -> Undecided {
        if self.writer.solution(on).is_some() || on == pair.on {
            return pair;
        }
        Undecided {
            on,
            headed: None,
            ..pair
        }
    }

    /// A pair as a blocked answer.
    pub(super) fn blocked<A>(&mut self, pair: Undecided) -> Conversion<A> {
        Conversion::Blocked(self.node(BlockedNode::Pair(pair)))
    }

    fn node(&mut self, node: BlockedNode) -> Blocked {
        Blocked {
            node: self.kept.memos_mut().block(node),
            of: std::marker::PhantomData,
        }
    }

    /// The pairs of both, the first's first.
    fn both(&mut self, first: Blocked, second: Blocked) -> Blocked {
        self.node(BlockedNode::Both(first.node, second.node))
    }

    /// The answer for two comparisons that must both hold: one that is
    /// apart decides, and the pairs of both that are blocked are kept,
    /// beside the difference where the comparison goes on past it
    /// (`Difference`). O(1).
    #[inline]
    pub fn and<A: Difference>(
        &mut self,
        one: Conversion<A>,
        other: Conversion<A>,
    ) -> Conversion<A> {
        match (one, other) {
            (Conversion::Equal, other) => other,
            (one, Conversion::Equal) => one,
            (Conversion::Blocked(one), Conversion::Blocked(other)) => {
                Conversion::Blocked(self.both(one, other))
            }
            (Conversion::Apart(apart), Conversion::Blocked(other)) => {
                let beside = self.beside_both(apart.beside(), Some(other));
                Conversion::Apart(apart.holding(beside))
            }
            (Conversion::Blocked(one), Conversion::Apart(apart)) => {
                let beside = self.beside_both(Some(one), apart.beside());
                Conversion::Apart(apart.holding(beside))
            }
            (Conversion::Apart(apart), Conversion::Apart(other)) => {
                let beside = self.beside_both(apart.beside(), other.beside());
                Conversion::Apart(apart.holding(beside))
            }
        }
    }

    /// The pairs of both that a difference holds beside it, the first's
    /// first.
    fn beside_both(&mut self, first: Option<Blocked>, second: Option<Blocked>) -> Option<Blocked> {
        match (first, second) {
            (Some(first), Some(second)) => Some(self.both(first, second)),
            (first, second) => first.or(second),
        }
    }

    /// The pairs of a blocked answer, in the order conversion met them.
    /// O(its nodes).
    // tidy(ends): nodes each made after the two it joins: no cycle
    pub fn blocked_pairs(&self, blocked: Blocked) -> Vec<Undecided> {
        let nodes = self.kept.memos();
        if let Some(BlockedNode::Pair(pair)) = nodes.blocked(blocked.node) {
            return vec![*pair];
        }
        let mut pairs = Vec::new();
        let mut work = vec![blocked.node];
        while let Some(at) = work.pop() {
            match nodes.blocked(at) {
                Some(BlockedNode::Pair(pair)) => pairs.push(*pair),
                Some(BlockedNode::Both(first, second)) => work.extend([*second, *first]),
                None => {}
            }
        }
        pairs
    }

    /// The pairs that are left of those conversion gave, as a blocked
    /// answer; equal where every one was decided.
    pub fn of_pairs(&mut self, pairs: Vec<Undecided>) -> Conversion {
        pairs.into_iter().fold(Conversion::Equal, |answer, pair| {
            let pair = self.blocked(pair);
            self.and(answer, pair)
        })
    }
}

/// What comparing two values answers. "Not yet" and "no" are two
/// answers: `Apart` holds only where nothing the comparison read waits on
/// an unknown, so it stays true whatever is solved later.
///
/// `A` is what an answer that they differ holds. Conversion's holds
/// nothing but that they differ (`No`); the question of where two types
/// differ holds the pairs blocked beside (`undecided.rs`, `Beside`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Conversion<A = No> {
    Equal,
    /// They differ, whatever is solved later: made only by
    /// `Check::different`, which gives `Blocked` where what was read
    /// met an unknown not solved yet.
    Apart(A),
    /// Not known until what the pairs wait on is solved: the two convert
    /// exactly where every pair does (`undecided.rs`).
    Blocked(Blocked),
}

impl<A> Conversion<A> {
    /// Whether the two differ, whatever is solved later.
    pub fn differs(&self) -> bool {
        matches!(self, Self::Apart(_))
    }

    /// Whether the two are one.
    pub(crate) fn is_equal(&self) -> bool {
        matches!(self, Self::Equal)
    }
}

impl<A: Difference> Conversion<A> {
    /// Whether a comparison of several pairs that must all hold ends at
    /// this answer: at a pair apart, but where the question goes on past
    /// every pair apart (`Difference::GOES_ON`).
    pub(super) fn ends(&self) -> bool {
        !A::GOES_ON && self.differs()
    }
}

/// What of `undecided.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait UndecidedForRules<'s> {
    /// What a comparison of a type found with a type expected answers:
    /// the one place a fit refuses, with the two types where they differ.
    ///
    /// # Errors
    ///
    /// `Mismatch`, `Level` where a fact about levels refused, and the
    /// unknown a blocked answer waits on.
    fn fitted_after(
        &mut self,
        comparison: Comparison,
        answer: Conversion,
        levels_refused: bool,
    ) -> Rule<()>;
    /// A comparison of a type found that is to fit the type expected,
    /// asked here.
    fn comparison_to_fit(&self, found: Value, expected: Value) -> Comparison;
    /// A comparison of two values that are to be one, asked here.
    fn comparison_to_be_one(&self, found: Value, expected: Value) -> Comparison;
    /// Refuses to answer a comparison where the refinement it was asked
    /// under is not in force: what came of its pairs is known there
    /// alone.
    ///
    /// # Errors
    ///
    /// `Misplaced` where it is not.
    fn answered_where_asked(&self, comparison: &Comparison) -> Result<(), Wrong>;
    /// A blocked answer as the refusal of a rule that cannot go on: it
    /// waits on the unknown of its first pair.
    fn refusal_of(&self, blocked: Blocked) -> luminus_rules_block_in_work::run::Refusal;
}

impl<'s> UndecidedForRules<'s> for Converting<'_, 's> {
    fn fitted_after(
        &mut self,
        comparison: Comparison,
        answer: Conversion,
        levels_refused: bool,
    ) -> Rule<()> {
        let (found, expected) = (comparison.found(), comparison.expected());
        match answer {
            Conversion::Equal => Ok(()),
            // A comparison that a fact about levels refused is refused
            // over the levels.
            Conversion::Apart(_) if levels_refused => Err(Wrong::Level.into()),
            Conversion::Apart(no) => Err(Refusal::Differs(
                Wrong::Mismatch,
                Differ {
                    found,
                    expected,
                    failed: no.failed(),
                },
            )),
            Conversion::Blocked(blocked) => Err(self.refusal_of(blocked)),
        }
    }

    fn comparison_to_fit(&self, found: Value, expected: Value) -> Comparison {
        Comparison {
            found,
            expected,
            refined: self.refinement(),
            attempt: self.work.attempt_now(),
            fit: true,
        }
    }

    fn comparison_to_be_one(&self, found: Value, expected: Value) -> Comparison {
        Comparison {
            fit: false,
            ..self.comparison_to_fit(found, expected)
        }
    }

    fn answered_where_asked(&self, comparison: &Comparison) -> Result<(), Wrong> {
        self.work.alive(comparison.attempt)?;
        match self.machine.region().in_force(comparison.refined) {
            true => Ok(()),
            false => Err(Wrong::Misplaced),
        }
    }

    fn refusal_of(&self, blocked: Blocked) -> luminus_rules_block_in_work::run::Refusal {
        match self.kept.first_waits_on(blocked) {
            Some(unknown) => luminus_rules_block_in_work::run::Refusal::Stuck(unknown),
            None => Wrong::malformed().into(),
        }
    }
}

impl crate::kept::ConversionKept<'_> {
    /// The unknown the first pair of a blocked answer waits on. O(the
    /// nodes above that pair).
    #[must_use]
    pub(crate) fn first_waits_on(&self, blocked: Blocked) -> Option<Unknown> {
        let mut at = blocked.node;
        loop {
            match self.memos().blocked(at)? {
                BlockedNode::Pair(pair) => return Some(pair.on),
                BlockedNode::Both(first, _) => at = *first,
            }
        }
    }
}
