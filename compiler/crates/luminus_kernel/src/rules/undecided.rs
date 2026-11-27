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
//! as a fit the elaborator asks or the proposer's application of values,
//! answers each comparison it left blocked beside its answer (`Fitted`),
//! and its asker goes on from them the same way. No one is handed a
//! blocked answer to solve: conversion calls no one, and neither does the
//! kernel.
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
use crate::rules::count::{Bracket, Opened};
use crate::rules::run::{Conversion, Refusal, Run, Wrong};
use crate::rules::value::Value;
use luminus_terms::Read as _;

/// A pair conversion could not decide: it waits on `on`, an unknown not
/// solved where the pair was made, since conversion reads an unknown
/// through a forced value. Only conversion makes one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Undecided<U> {
    left: Value<U>,
    right: Value<U>,
    on: U,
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

impl<U: Copy> Undecided<U> {
    pub(crate) fn new(
        left: Value<U>,
        right: Value<U>,
        on: U,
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
    pub fn on(&self) -> U {
        self.on
    }

    /// The two values, as the comparison met them.
    pub fn sides(&self) -> (Value<U>, Value<U>) {
        (self.left, self.right)
    }

    /// The unknown at the head of a side, that side, and the other:
    /// where it fits the other, it is solved by it. None where the pair
    /// read the unknown inside a value and no side is headed by it.
    pub fn headed(&self) -> Option<(U, Value<U>, Value<U>)> {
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
pub struct Blocked<U> {
    /// The index of the node, which names any node the list can hold.
    node: usize,
    of: std::marker::PhantomData<U>,
}

/// What an answer that two values differ holds, which says how a
/// comparison of several pairs that must all hold joins their answers:
/// conversion's holds nothing and ends at the first pair apart (`No`);
/// the question of where two values differ holds the pairs blocked
/// beside and goes on past every pair apart (`Beside`).
pub trait Difference<U>: Copy {
    /// Whether a comparison goes on past a pair apart.
    const GOES_ON: bool;

    /// That the two differ, as conversion found it.
    fn made(no: No) -> Self;

    /// The pairs it holds blocked beside the difference.
    fn beside(self) -> Option<Blocked<U>>;

    /// The same difference, holding these pairs beside it.
    #[must_use]
    fn holding(self, beside: Option<Blocked<U>>) -> Self;
}

impl<U> Difference<U> for No {
    const GOES_ON: bool = false;

    fn made(no: No) -> Self {
        no
    }

    fn beside(self) -> Option<Blocked<U>> {
        None
    }

    fn holding(self, _: Option<Blocked<U>>) -> Self {
        self
    }
}

/// That two values differ, with the pairs the comparison left blocked
/// beside where they differ, past every pair apart: what the question
/// of where two values differ answers (`Check::blocked_beside`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Beside<U> {
    blocked: Option<Blocked<U>>,
}

impl<U: Copy> Difference<U> for Beside<U> {
    const GOES_ON: bool = true;

    fn made(_: No) -> Self {
        Self { blocked: None }
    }

    fn beside(self) -> Option<Blocked<U>> {
        self.blocked
    }

    fn holding(self, beside: Option<Blocked<U>>) -> Self {
        Self { blocked: beside }
    }
}

/// A node of what conversion left blocked: a pair, or the pairs of two
/// nodes, the first's first.
#[derive(Clone, Copy, Debug)]
pub(crate) enum BlockedNode<U> {
    Pair(Undecided<U>),
    Both(usize, usize),
}

/// A comparison of a type found with a type expected, which a rule that
/// asks a part at a type, or a question that compares one, answers with
/// what conversion left blocked (`Waiting`, `Fitted`), so that whoever
/// can wait keeps it.
#[derive(Clone, Copy, Debug)]
pub struct Comparison<U> {
    pub found: Value<U>,
    pub expected: Value<U>,
}

/// What a part asked at a type comes to, for a rule that is a value
/// (`Check::has_type_or_waits`): it has the type, or the comparison is
/// blocked and the rule hands it to its driver.
pub(crate) enum Compared<U> {
    Holds,
    Waits(Blocked<U>, Comparison<U>),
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
pub struct Waiting<U, S> {
    rule: S,
    blocked: Blocked<U>,
    comparison: Comparison<U>,
}

impl<U: Copy, S> Waiting<U, S> {
    pub(crate) fn new(rule: S, blocked: Blocked<U>, comparison: Comparison<U>) -> Self {
        Self {
            rule,
            blocked,
            comparison,
        }
    }

    /// What conversion could not decide.
    pub fn blocked(&self) -> Blocked<U> {
        self.blocked
    }

    /// The two types compared.
    pub fn comparison(&self) -> Comparison<U> {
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
    pub fn answered<'s, R: Run<'s, Unknown = U>>(
        self,
        check: &mut Check<'s, R>,
        answer: Conversion<U>,
    ) -> Result<S::Step, Refusal<U>>
    where
        S: GoesOn<'s, R>,
    {
        match check.fitted_after(self.comparison, answer) {
            Ok(()) => self.rule.go_on(check),
            Err(refusal) => self.rule.refused(check, refusal),
        }
    }
}

/// What a question of the kernel answers where it compares a value with
/// a type on the way, as the proposer's application of values does: its
/// answer, and each comparison conversion left blocked, which its asker
/// goes on from as a driver goes on from a step that waits. The answer
/// comes only from `Fitted::answered`, told what came of each, so no
/// asker takes a blocked comparison for one that holds.
#[must_use]
pub struct Fitted<U, T> {
    answer: T,
    waiting: Vec<(Blocked<U>, Comparison<U>)>,
    /// Whether the values compared are values given to binders: a
    /// mismatch is then `Unfitted`.
    of_values: bool,
}

impl<U: Copy, T> Fitted<U, T> {
    pub(crate) fn new(
        answer: T,
        waiting: Vec<(Blocked<U>, Comparison<U>)>,
        of_values: bool,
    ) -> Self {
        Self {
            answer,
            waiting,
            of_values,
        }
    }

    /// Each comparison conversion left blocked, in the order it was asked.
    #[must_use]
    pub fn waiting(&self) -> &[(Blocked<U>, Comparison<U>)] {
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
    pub fn answered<'s, R: Run<'s, Unknown = U>>(
        self,
        check: &mut Check<'s, R>,
        answers: Vec<Conversion<U>>,
    ) -> Result<T, Refusal<U>> {
        if answers.len() != self.waiting.len() {
            return Err(Wrong::Malformed.into());
        }
        for ((_, comparison), answer) in self.waiting.into_iter().zip(answers) {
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
pub enum Next<'s, R: Run<'s>, S: GoesOn<'s, R>> {
    Step(S::Step),
    /// Boxed, since it is rare and the step after is moved at each step.
    Waits(Box<Waiting<R::Unknown, S>>),
}

pub(crate) mod sealed {
    pub trait Sealed {}
}

/// Where a rule that is a value stopped at a comparison, and how it goes
/// on once its driver answered. Sealed: each rule that is a value has
/// one, in its module.
pub trait GoesOn<'s, R: Run<'s>>: sealed::Sealed {
    /// What the rule answers to its next step.
    type Step;

    /// Goes on from the step that compared, as if the two types were
    /// one.
    ///
    /// # Errors
    ///
    /// What the next step refuses.
    fn go_on(self, check: &mut Check<'s, R>) -> Result<Self::Step, Refusal<R::Unknown>>;

    /// What the rule answers where the comparison is refused once the
    /// driver answered: the refusal, as where conversion refuses at
    /// once. A rule that answers a refused comparison otherwise, or ends
    /// what it holds open first, says so here.
    ///
    /// # Errors
    ///
    /// The refusal, or what the rule makes of it.
    fn refused(
        self,
        check: &mut Check<'s, R>,
        refusal: Refusal<R::Unknown>,
    ) -> Result<Self::Step, Refusal<R::Unknown>>
    where
        Self: Sized,
    {
        let _ = check;
        Err(refusal)
    }
}

/// A question asked at last (`Check::at_last_begins`): whether the one
/// around was. Only `Check::at_last_ends` takes it.
#[derive(Debug)]
#[must_use]
pub struct AtLast(bool, Opened);

/// What is asked of a pair as it was asked (`Check::as_asked_begins`):
/// whether levels were set aside for it. Only `Check::as_asked_ends`
/// takes it.
#[derive(Debug)]
#[must_use]
pub struct AsAsked(bool, Opened);

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Opens a question asked at last, as the end of a definition asks
    /// the comparisons still waiting, and the pairs it leaves blocked
    /// gone on from at last too: two calls of one definition that wait
    /// are compared by their arguments until `at_last_ends`. O(1).
    pub fn at_last_begins(&mut self) -> AtLast {
        let around = std::mem::replace(&mut self.state.at_last, true);
        AtLast(around, self.bracket_opens(Bracket::AtLast))
    }

    /// Closes the question `at_last_begins` opened, with what it
    /// answered. O(1).
    pub fn at_last_ends<T>(&mut self, at_last: AtLast, answer: T) -> T {
        if self.bracket_closes(Bracket::AtLast, at_last.1) {
            self.state.at_last = at_last.0;
        }
        answer
    }

    /// A pair asked again as it was asked first, once what it waited on
    /// is solved: by conversion alone.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn asked_again(
        &mut self,
        pair: &Undecided<R::Unknown>,
    ) -> Result<Conversion<R::Unknown>, Wrong> {
        let asked = self.as_asked_begins(pair);
        let answer = if pair.fit {
            self.conversion_fit(pair.left, pair.right)
        } else {
            self.conversion(pair.left, pair.right)
        };
        self.as_asked_ends(asked, answer)
    }

    /// Opens what is asked of a pair as it was asked: with levels set
    /// aside where they were, until `as_asked_ends`. O(1).
    pub fn as_asked_begins(&mut self, pair: &Undecided<R::Unknown>) -> AsAsked {
        if pair.levels_aside {
            self.state.levels_aside += 1;
        }
        AsAsked(pair.levels_aside, self.bracket_opens(Bracket::AsAsked))
    }

    /// Closes what `as_asked_begins` opened, with what it answered. O(1).
    pub fn as_asked_ends<T>(&mut self, asked: AsAsked, answer: T) -> T {
        if self.bracket_closes(Bracket::AsAsked, asked.1) && asked.0 {
            self.state.levels_aside -= 1;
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
    pub fn waiting_on(&self, pair: Undecided<R::Unknown>, on: R::Unknown) -> Undecided<R::Unknown> {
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
    pub(crate) fn blocked<A>(&mut self, pair: Undecided<R::Unknown>) -> Conversion<R::Unknown, A> {
        Conversion::Blocked(self.node(BlockedNode::Pair(pair)))
    }

    fn node(&mut self, node: BlockedNode<R::Unknown>) -> Blocked<R::Unknown> {
        let blocked = &mut self.state.region.blocked;
        blocked.push(node);
        Blocked {
            node: blocked.len() - 1,
            of: std::marker::PhantomData,
        }
    }

    /// The pairs of both, the first's first.
    fn both(
        &mut self,
        first: Blocked<R::Unknown>,
        second: Blocked<R::Unknown>,
    ) -> Blocked<R::Unknown> {
        self.node(BlockedNode::Both(first.node, second.node))
    }

    /// The unknown the first pair of a blocked answer waits on. O(the
    /// nodes above that pair).
    pub fn first_waits_on(&self, blocked: Blocked<R::Unknown>) -> Option<R::Unknown> {
        let mut at = blocked.node;
        loop {
            match self.state.region.blocked.get(at)? {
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
    pub fn and<A: Difference<R::Unknown>>(
        &mut self,
        one: Conversion<R::Unknown, A>,
        other: Conversion<R::Unknown, A>,
    ) -> Conversion<R::Unknown, A> {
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
    fn beside_both(
        &mut self,
        first: Option<Blocked<R::Unknown>>,
        second: Option<Blocked<R::Unknown>>,
    ) -> Option<Blocked<R::Unknown>> {
        match (first, second) {
            (Some(first), Some(second)) => Some(self.both(first, second)),
            (first, second) => first.or(second),
        }
    }

    /// The pairs of a blocked answer, in the order conversion met them.
    /// O(its nodes).
    pub fn blocked_pairs(&self, blocked: Blocked<R::Unknown>) -> Vec<Undecided<R::Unknown>> {
        let nodes = &self.state.region.blocked;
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
    pub fn of_pairs(&mut self, pairs: Vec<Undecided<R::Unknown>>) -> Conversion<R::Unknown> {
        pairs.into_iter().fold(Conversion::Equal, |answer, pair| {
            let pair = self.blocked(pair);
            self.and(answer, pair)
        })
    }

    /// A blocked answer as the refusal of a rule that cannot go on: it
    /// waits on the unknown of its first pair.
    pub(crate) fn refusal_of(
        &self,
        blocked: Blocked<R::Unknown>,
    ) -> crate::rules::run::Refusal<R::Unknown> {
        match self.first_waits_on(blocked) {
            Some(unknown) => crate::rules::run::Refusal::Stuck(unknown),
            None => Wrong::Malformed.into(),
        }
    }
}
