//! What conversion could not decide, and the one place it is handed to
//! whoever runs the rules.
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
//! **Apart** keeps the pairs met unsolved on the way to it (`Unequal`).
//! No answer rests on them, but whoever solves solves them as it would
//! have met them, so what it learns stays for what is asked next: a cast
//! of a constructor along a hypothesis reads the fields solved by the
//! comparison that found the two types apart.
//!
//! A rule that compares and needs the answer before it goes on asks
//! `convert`, `convert_fit` or `convert_at_last` here: conversion, then
//! what it left blocked handed to whoever runs the rules
//! (`Run::undecided`), which solves what it can from the pairs and asks
//! the rest again. A rule that asks a part at a type hands the comparison
//! too (`Comparison`), so that a run that can wait keeps it and the rule
//! goes on. That call goes once a rule hands its driver what it waits on
//! instead of asking it.
//!
//! The pairs hold values of the check, so they are kept in its region
//! (`Region::blocked`), a pair or two lists joined in each node, and a
//! blocked answer names its node: an answer is as small as a value and
//! is copied, so conversion pays nothing for it where it answers equal or
//! apart. Joining two blocked answers is one node, and reading the pairs
//! of one is O(its nodes). An attempt given up takes its nodes back with
//! its values.

use crate::rules::check::Check;
use crate::rules::run::{Conversion, Run, Wrong};
use crate::rules::value::Value;

/// A pair conversion could not decide: it waits on `on`, an unknown not
/// solved yet. Only conversion makes one.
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

    /// The same pair, waiting on another unknown, which whoever tried to
    /// solve it found it waits on.
    #[must_use]
    pub fn waiting_on(self, on: U) -> Self {
        Self { on, ..self }
    }
}

/// What a blocked comparison could not decide, one pair or more: its
/// node in the region of the check (`Check::blocked_pairs`). Only
/// conversion makes one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Blocked<U> {
    /// One past the index of the node, so that an answer that may hold
    /// none is as small as one that holds one.
    node: std::num::NonZeroU32,
    of: std::marker::PhantomData<U>,
}

impl<U> Blocked<U> {
    fn index(self) -> usize {
        self.node.get() as usize - 1
    }
}

/// That two values differ whatever is solved later, and the pairs the
/// comparison met unsolved on the way to that, which no answer rests on:
/// whoever solves solves them as it meets them, and what it learned of
/// them stays for whatever is asked next, as a cast of the two along a
/// hypothesis.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Unequal<U> {
    no: crate::rules::convert::No,
    before: Option<Blocked<U>>,
}

impl<U> Unequal<U> {
    pub(crate) fn new(no: crate::rules::convert::No) -> Self {
        Self { no, before: None }
    }

    /// That the two differ.
    pub fn no(&self) -> crate::rules::convert::No {
        self.no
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
/// asks a part at a type hands with what conversion left blocked, so
/// that whoever can wait keeps it (`Run::undecided`).
#[derive(Clone, Copy, Debug)]
pub struct Comparison<U> {
    pub found: Value<U>,
    pub expected: Value<U>,
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Whether two values convert, with what conversion leaves blocked
    /// handed to whoever runs the rules.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn convert(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Result<Conversion<R::Unknown>, Wrong> {
        let answer = self.conversion(left, right)?;
        self.handed_on(answer, None)
    }

    /// Whether a type found fits a type expected (`conversion_fit`), with
    /// what conversion leaves blocked handed to whoever runs the rules,
    /// and the comparison with it where the rule goes on with it kept
    /// (`Check::fits_kept`).
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub(crate) fn convert_fit(
        &mut self,
        found: Value<R::Unknown>,
        expected: Value<R::Unknown>,
        kept: Option<Comparison<R::Unknown>>,
    ) -> Result<Conversion<R::Unknown>, Wrong> {
        let answer = self.conversion_fit(found, expected)?;
        self.handed_on(answer, kept)
    }

    /// `conversion_at_last`, with what it leaves blocked handed to
    /// whoever runs the rules, which asks its pairs at last too.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn convert_at_last(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Result<Conversion<R::Unknown>, Wrong> {
        self.state.at_last = true;
        let answer = self
            .conversion(left, right)
            .and_then(|answer| self.handed_on(answer, None));
        self.state.at_last = false;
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
        self.as_asked(pair, |check| {
            if pair.fit {
                check.conversion_fit(pair.left, pair.right)
            } else {
                check.conversion(pair.left, pair.right)
            }
        })
    }

    /// Runs `inside` as the pair was asked: with levels set aside where
    /// they were.
    pub fn as_asked<T>(
        &mut self,
        pair: &Undecided<R::Unknown>,
        inside: impl FnOnce(&mut Self) -> T,
    ) -> T {
        if pair.levels_aside {
            self.levels_aside(inside)
        } else {
            inside(self)
        }
    }

    /// A pair as a blocked answer.
    pub(crate) fn blocked(&mut self, pair: Undecided<R::Unknown>) -> Conversion<R::Unknown> {
        Conversion::Blocked(self.node(BlockedNode::Pair(pair)))
    }

    fn node(&mut self, node: BlockedNode<R::Unknown>) -> Blocked<R::Unknown> {
        let blocked = &mut self.state.region.blocked;
        blocked.push(node);
        Blocked {
            node: u32::try_from(blocked.len())
                .ok()
                .and_then(std::num::NonZeroU32::new)
                .unwrap_or(std::num::NonZeroU32::MAX),
            of: std::marker::PhantomData,
        }
    }

    /// The pairs of both, the first's first.
    fn both(
        &mut self,
        first: Option<Blocked<R::Unknown>>,
        second: Option<Blocked<R::Unknown>>,
    ) -> Option<Blocked<R::Unknown>> {
        match (first, second) {
            (Some(first), Some(second)) => {
                Some(self.node(BlockedNode::Both(first.index(), second.index())))
            }
            (first, second) => first.or(second),
        }
    }

    /// The unknown the first pair of a blocked answer waits on. O(the
    /// nodes above that pair).
    pub fn first_waits_on(&self, blocked: Blocked<R::Unknown>) -> Option<R::Unknown> {
        let mut at = blocked.index();
        loop {
            match self.state.region.blocked.get(at)? {
                BlockedNode::Pair(pair) => return Some(pair.on),
                BlockedNode::Both(first, _) => at = *first,
            }
        }
    }

    /// The answer for two comparisons that must both hold: one that is
    /// apart decides, with every pair met on the way, and the pairs of
    /// both that are blocked are kept.
    #[inline]
    pub fn and(
        &mut self,
        one: Conversion<R::Unknown>,
        other: Conversion<R::Unknown>,
    ) -> Conversion<R::Unknown> {
        match (one, other) {
            (Conversion::Equal, other) => other,
            (one, Conversion::Equal) => one,
            (Conversion::Blocked(one), Conversion::Blocked(other)) => {
                Conversion::Blocked(self.node(BlockedNode::Both(one.index(), other.index())))
            }
            (Conversion::Apart(apart), Conversion::Blocked(other)) => Conversion::Apart(Unequal {
                before: self.both(apart.before, Some(other)),
                ..apart
            }),
            (Conversion::Blocked(one), Conversion::Apart(apart)) => Conversion::Apart(Unequal {
                before: self.both(Some(one), apart.before),
                ..apart
            }),
            (Conversion::Apart(apart), Conversion::Apart(other)) => Conversion::Apart(Unequal {
                before: self.both(apart.before, other.before),
                ..apart
            }),
        }
    }

    /// The pairs of a blocked answer, in the order conversion met them.
    /// O(its nodes).
    pub fn blocked_pairs(&self, blocked: Blocked<R::Unknown>) -> Vec<Undecided<R::Unknown>> {
        let nodes = &self.state.region.blocked;
        if let Some(BlockedNode::Pair(pair)) = nodes.get(blocked.index()) {
            return vec![*pair];
        }
        let mut pairs = Vec::new();
        let mut work = vec![blocked.index()];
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

    /// The one place a blocked answer is handed to whoever runs the
    /// rules.
    fn handed_on(
        &mut self,
        answer: Conversion<R::Unknown>,
        kept: Option<Comparison<R::Unknown>>,
    ) -> Result<Conversion<R::Unknown>, Wrong> {
        match answer {
            Conversion::Blocked(blocked) => R::undecided(self, blocked, kept),
            // What was met on the way is solved as it was met; the answer
            // stays that the two differ.
            Conversion::Apart(Unequal {
                no,
                before: Some(before),
            }) => {
                R::undecided(self, before, None)?;
                Ok(Conversion::Apart(Unequal::new(no)))
            }
            answer => Ok(answer),
        }
    }
}
