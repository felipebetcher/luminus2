//! What conversion could not decide, the one place it is handed to
//! whoever runs the rules, and where two values differ.
//!
//! Conversion answers equal, apart or blocked, and calls no one
//! (`convert.rs`). **Blocked** is the list of the pairs it could not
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
//! driver solves what it can from the pairs, keeps what still waits to
//! ask again, and answers what came of it; the rule then goes on from
//! that step (`GoesOn::go_on`), and the answer is refused or told the run
//! from the one place a fit is (`Check::fitted_after`). Where the
//! answer is refused, the rule says what it comes to (`GoesOn::refused`):
//! the refusal, or, for the rule of a part found where a type is asked,
//! the part given back for whoever casts. A question that is no rule,
//! as a fit the checker asks or the proposer's application of values,
//! answers each comparison it left blocked beside its answer (`Fitted`),
//! and its asker goes on from them the same way. No one is handed a
//! blocked answer to solve: conversion calls no one, and neither does any
//! rule.
//!
//! The pairs hold values of the check, so they are kept in its region
//! (`Region::blocked`), a pair or two lists joined in each node, and a
//! blocked answer names its node by its index: an answer is copied, and
//! conversion pays nothing for the pairs where it answers equal or
//! apart. Joining two blocked answers is one node, and reading the pairs
//! of one is O(its nodes). An attempt given up takes its nodes back with
//! its values.

use crate::rules::check::Check;
use crate::rules::convert::No;
use crate::rules::count::Driver;
use crate::rules::run::{Conversion, Refusal, Wrong};
use crate::rules::value::Value;
use luminus_terms::Read as _;
use luminus_terms::Unknown;

/// A pair conversion could not decide: it waits on `on`, an unknown not
/// solved where the pair was made, since conversion reads an unknown
/// through a forced value. Only conversion makes one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Undecided {
    left: Value,
    right: Value,
    on: Unknown,
    /// Which side is headed by `on`, where one is.
    headed: Option<Side>,
    fit: bool,
    levels_aside: bool,
}

/// A side of a pair.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Side {
    Left,
    Right,
}

impl Undecided {
    pub(crate) fn new(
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
pub(crate) struct Beside {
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
/// can wait keeps it. Only the rules make one: it holds the refinement
/// in force where it was asked, where alone its answer holds, so it is
/// answered only where that refinement is in force and asked again
/// under it (`Check::where_asked`).
#[derive(Clone, Copy, Debug)]
pub struct Comparison {
    found: Value,
    expected: Value,
    refined: Option<crate::rules::value::Refinement>,
    /// The attempt it was asked in (`Attempts`).
    attempt: u32,
}

impl Comparison {
    pub(crate) fn new(check: &Check<'_>, found: Value, expected: Value) -> Self {
        Self {
            found,
            expected,
            refined: check.refinement(),
            attempt: check.serials.now(),
        }
    }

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
}

/// What a part asked at a type comes to, for a rule that is a value
/// (`Check::has_type_or_waits`): it has the type, or the comparison is
/// blocked and the rule hands it to its driver.
pub(crate) enum Compared {
    Holds,
    Waits(Blocked, Comparison),
}

/// A rule that is a value, stopped at a comparison of a type found with
/// a type expected that conversion left blocked (`call.rs`, the top).
/// The step that compared has done nothing it must undo: what it was
/// given is held here, not taken. Its driver reads the pairs and the two
/// types, solves what it can or keeps the comparison to ask again once
/// what it waits on is solved, and answers what came of it; the rule
/// then goes on from that step. `S` is where the rule stopped, which
/// only the rule reads.
#[must_use]
pub struct Waiting<S> {
    rule: S,
    blocked: Blocked,
    comparison: Comparison,
}

impl<S> Waiting<S> {
    pub(crate) fn new(rule: S, blocked: Blocked, comparison: Comparison) -> Self {
        Self {
            rule,
            blocked,
            comparison,
        }
    }

    /// What conversion could not decide.
    pub fn blocked(&self) -> Blocked {
        self.blocked
    }

    /// The two types compared.
    pub fn comparison(&self) -> Comparison {
        self.comparison
    }

    /// The rule goes on, given what came of the pairs: equal where the
    /// driver solved them or keeps them to ask again, apart where a pair
    /// is apart once solved, blocked where it neither solves nor keeps
    /// them. A run with no unknown is never asked, and answers what it
    /// was given.
    ///
    /// # Errors
    ///
    /// `Mismatch` or `Level` where the two are apart, the unknown a
    /// blocked answer waits on, and what the next step refuses.
    pub fn answered<'s>(self, check: &mut Check<'s>, answer: Conversion) -> Result<S::Step, Refusal>
    where
        S: GoesOn,
    {
        check.answered_where_asked(&self.comparison)?;
        match check.fitted_after(self.comparison, answer) {
            Ok(()) => self.rule.go_on(check),
            Err(refusal) => self.rule.refused(check, refusal),
        }
    }
}

/// What a question of the rules answers where it compares a value with
/// a type on the way, as the proposer's application of values does: its
/// answer, and each comparison conversion left blocked, which its asker
/// goes on from as a driver goes on from a step that waits. The answer
/// comes only from `Fitted::answered`, told what came of each, so no
/// asker takes a blocked comparison for one that holds.
#[must_use]
pub struct Fitted<T> {
    answer: T,
    waiting: Vec<(Blocked, Comparison)>,
    /// Whether the values compared are values given to binders: a
    /// mismatch is then `Unfitted`.
    of_values: bool,
}

impl<T> Fitted<T> {
    pub(crate) fn new(answer: T, waiting: Vec<(Blocked, Comparison)>, of_values: bool) -> Self {
        Self {
            answer,
            waiting,
            of_values,
        }
    }

    /// Each comparison conversion left blocked, in the order it was asked.
    #[must_use]
    pub fn waiting(&self) -> &[(Blocked, Comparison)] {
        &self.waiting
    }

    /// The answer, told what came of the pairs of each comparison, in
    /// their order: refused or told the run from the one place a fit is
    /// (`Check::fitted_after`).
    ///
    /// # Errors
    ///
    /// `Mismatch`, or `Unfitted` for values given to binders, `Level`, the
    /// unknown an answer still blocked waits on, and `Malformed` where the
    /// answers are not one for each comparison.
    pub fn answered<'s>(
        self,
        check: &mut Check<'s>,
        answers: Vec<Conversion>,
    ) -> Result<T, Refusal> {
        if answers.len() != self.waiting.len() {
            return Err(Wrong::Malformed.into());
        }
        for ((_, comparison), answer) in self.waiting.into_iter().zip(answers) {
            check.answered_where_asked(&comparison)?;
            match check.fitted_after(comparison, answer) {
                Ok(()) => {}
                Err(refusal) if self.of_values && refusal.is_mismatch() => {
                    return Err(refusal.unfitted());
                }
                Err(refusal) => return Err(refusal),
            }
        }
        Ok(self.answer)
    }
}

/// What a step answers where the one part it asks is compared with a
/// type: the step after it, or that the comparison waits, with the rule
/// stopped at `S`.
#[must_use]
pub enum Next<S: GoesOn> {
    Step(S::Step),
    /// Boxed, since it is rare and the step after is moved at each step.
    Waits(Box<Waiting<S>>),
}

pub(crate) mod sealed {
    pub trait Sealed {}
}

/// Where a rule that is a value stopped at a comparison, and how it goes
/// on once its driver answered. Sealed: each rule that is a value has
/// one, in its module.
pub trait GoesOn: sealed::Sealed {
    /// What the rule answers to its next step.
    type Step;

    /// Goes on from the step that compared, as if the two types were
    /// one.
    ///
    /// # Errors
    ///
    /// What the next step refuses.
    fn go_on<'s>(self, check: &mut Check<'s>) -> Result<Self::Step, Refusal>;

    /// What the rule answers where the comparison is refused once the
    /// driver answered: the refusal, as where conversion refuses at
    /// once. A rule that answers a refused comparison otherwise, or ends
    /// what it holds open first, says so here.
    ///
    /// # Errors
    ///
    /// The refusal, or what the rule makes of it.
    fn refused<'s>(self, check: &mut Check<'s>, refusal: Refusal) -> Result<Self::Step, Refusal>
    where
        Self: Sized,
    {
        let _ = check;
        Err(refusal)
    }
}

impl<'s> Check<'s> {
    /// Asks a question at last, the driver's `inside`, as the end of a
    /// definition asks the comparisons still waiting, and the pairs it
    /// leaves blocked gone on from at last too: two calls of one
    /// definition that wait are compared by their arguments inside it.
    /// O(1) beside `inside`.
    pub fn at_last<D: Driver<'s>, T>(driver: &mut D, inside: impl FnOnce(&mut D) -> T) -> T {
        let check = driver.check();
        let around = std::mem::replace(&mut check.comparisons.at_last, true);
        let opened = check.bracket_opens();
        let answer = inside(driver);
        let check = driver.check();
        if check.bracket_closes(opened) {
            check.comparisons.at_last = around;
        }
        answer
    }

    /// Asks a comparison again, the driver's `inside`, under the
    /// refinement it was asked under, and comes back to the one in force
    /// before: a comparison kept is asked again where alone its answer
    /// holds, whatever is in force where it is taken up. O(the
    /// refinements between the two, both ways) beside `inside`.
    ///
    /// # Errors
    ///
    /// `Misplaced` where it was asked in an attempt given up, and nothing
    /// is run.
    pub fn where_asked<D: Driver<'s>, T>(
        driver: &mut D,
        comparison: &Comparison,
        inside: impl FnOnce(&mut D) -> T,
    ) -> Result<T, Wrong> {
        let check = driver.check();
        check.alive(comparison.attempt)?;
        let around = check.refinement();
        check.refine_to(comparison.refined);
        let opened = check.bracket_opens();
        let answer = inside(driver);
        let check = driver.check();
        if check.bracket_closes(opened) {
            check.refine_to(around);
        }
        Ok(answer)
    }

    /// Refuses to answer a comparison where the refinement it was asked
    /// under is not in force: what came of its pairs is known there
    /// alone.
    ///
    /// # Errors
    ///
    /// `Misplaced` where it is not.
    fn answered_where_asked(&self, comparison: &Comparison) -> Result<(), Wrong> {
        self.alive(comparison.attempt)?;
        match self.in_force(comparison.refined) {
            true => Ok(()),
            false => Err(Wrong::Misplaced),
        }
    }

    /// A pair asked again as it was asked first, once what it waited on
    /// is solved: by conversion alone.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn asked_again(&mut self, pair: &Undecided) -> Result<Conversion, Wrong> {
        Self::as_asked(self, pair, |check| {
            if pair.fit {
                check.conversion_fit(pair.left, pair.right)
            } else {
                check.conversion(pair.left, pair.right)
            }
        })
    }

    /// Asks of a pair as it was asked, the driver's `inside`: with levels
    /// set aside where they were. O(1) beside `inside`.
    pub fn as_asked<D: Driver<'s>, T>(
        driver: &mut D,
        pair: &Undecided,
        inside: impl FnOnce(&mut D) -> T,
    ) -> T {
        let check = driver.check();
        if pair.levels_aside {
            check.comparisons.levels_aside += 1;
        }
        let opened = check.bracket_opens();
        let answer = inside(driver);
        let check = driver.check();
        if check.bracket_closes(opened) && pair.levels_aside {
            check.comparisons.levels_aside -= 1;
        }
        answer
    }

    /// The pair, waiting on another unknown, which whoever tried to solve
    /// it found it waits on; as it was where that one is solved already.
    /// So a pair waits only on an unknown not solved, and whoever keeps
    /// it asks it again only once one is solved. No side is headed by
    /// that other unknown, so the pair is no longer one to solve by its
    /// head: it is asked again.
    #[must_use]
    pub fn waiting_on(&self, pair: Undecided, on: Unknown) -> Undecided {
        if self.work.solution(on).is_some() || on == pair.on {
            return pair;
        }
        Undecided {
            on,
            headed: None,
            ..pair
        }
    }

    /// A pair as a blocked answer.
    pub(crate) fn blocked<A>(&mut self, pair: Undecided) -> Conversion<A> {
        Conversion::Blocked(self.node(BlockedNode::Pair(pair)))
    }

    fn node(&mut self, node: BlockedNode) -> Blocked {
        let blocked = &mut self.memos.blocked;
        blocked.push(node);
        Blocked {
            node: blocked.len() - 1,
            of: std::marker::PhantomData,
        }
    }

    /// The pairs of both, the first's first.
    fn both(&mut self, first: Blocked, second: Blocked) -> Blocked {
        self.node(BlockedNode::Both(first.node, second.node))
    }

    /// The unknown the first pair of a blocked answer waits on. O(the
    /// nodes above that pair).
    pub fn first_waits_on(&self, blocked: Blocked) -> Option<Unknown> {
        let mut at = blocked.node;
        loop {
            match self.memos.blocked.get(at)? {
                BlockedNode::Pair(pair) => return Some(pair.on),
                BlockedNode::Both(first, _) => at = *first,
            }
        }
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
    pub fn blocked_pairs(&self, blocked: Blocked) -> Vec<Undecided> {
        let nodes = &self.memos.blocked;
        if let Some(BlockedNode::Pair(pair)) = nodes.get(blocked.node) {
            return vec![*pair];
        }
        let mut pairs = Vec::new();
        let mut work = vec![blocked.node];
        while let Some(at) = work.pop() {
            match nodes.get(at) {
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

    /// A blocked answer as the refusal of a rule that cannot go on: it
    /// waits on the unknown of its first pair.
    pub(crate) fn refusal_of(&self, blocked: Blocked) -> crate::rules::run::Refusal {
        match self.first_waits_on(blocked) {
            Some(unknown) => crate::rules::run::Refusal::Stuck(unknown),
            None => Wrong::Malformed.into(),
        }
    }
}
