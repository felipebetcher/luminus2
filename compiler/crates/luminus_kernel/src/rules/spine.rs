//! The steps of a rule that compares (`Check::weak_head` and conversion):
//! what opens a neutral that evaluation leaves waiting, in one order, over
//! one walk of its spine.
//!
//! **The spine.** A neutral is its head and the eliminations on it, a
//! node each, each node naming the one below (`of`): a call, a field, a
//! `match`. A step looks at the bottom (the cast, the call, the `match`
//! nearest the head) and gives the value of the spine up to some node.
//! `Spine` is the nodes from the lowest to the neutral asked, made by one
//! loop (`Check::spine`), and a step takes it and no neutral, so no step
//! can see only the top: a step of its own walk saw `bits_of` under a
//! `match` as no call (unit 30, unit 43). What a step gives is eliminated
//! again by the nodes above it, here, kept in the cell of the node it is
//! the value of where the step says so (`Stepped`).
//!
//! **The order.** A cast by the heads of its two types (`cast.rs`); a
//! call of a definition that unfolds only on closed arguments, on closed
//! ones (`convert.rs`, `held_call`); a `match` on a proof by its indices
//! (`proposition.rs`); a call of a declared function whose result names
//! its value (`equation.rs`); a call of a function the checker runs
//! (`constant.rs`); a call of a function the rules compute whose operand
//! one of those opens (`convert.rs`, `operands_step`); and an array that
//! repeats an item a count that was no closed number as it stood
//! (`convert.rs`, `repeated_step`). Each reads the weak head of a type,
//! which may come back here.
//!
//! No step reads a spine of calls and projections whose head is a
//! variable or an unknown (`State::waits_on_its_head`): a step added that
//! does takes that function with it.
//!
//! **Whole.** A neutral is whole where nothing opens it: evaluation
//! leaves it waiting, no step here opens it, and no rule of computation
//! reads it (`computation.rs`). The question is asked of a neutral at
//! each level of a spine, since two spines are compared level by level,
//! and answering it at each by its own walk costs the square of the
//! depth. It is answered once for the spine: every level holds the head,
//! the call at the bottom and the `match` nearest the head, which is all
//! a step reads, and a rule reads the call at the bottom whatever
//! eliminates it (`head_call`), so where the neutral asked is whole,
//! every level under it is, and one pass marks them, down to a level
//! marked already (`Check::waits_whole`). A cast at the head computes
//! with what eliminates it, so there only the neutral asked is marked.
//!
//! What decides whether a rule reads the neutral is the rules in force on
//! its head (`InForce::on`), never whether the run has any. Each caller
//! asks it of the neutral before it marks: conversion of the call at its
//! head (`Check::rule_step_where_stuck`), `Check::weak_head` on the way
//! to it from where the reading began (`read_on_the_way`); where that
//! way ended at a value of its own, a step taken again, it is whole where
//! no rule is in force on its head (`Check::rules_on_head`).
//!
//! The mark is a waiting answer of the region (`Region::stuck`,
//! `answers.rs`), kept with what its reading read. It hangs on each
//! unknown the reading met, and solving one drops it. It is not read
//! under a refinement that came in after it, which may give the head, or
//! an argument a rule matches, a value. It is dropped where a refinement
//! it read ends or the position moves where it read a member of the block
//! in work. The rules in force do not change while a check runs: they
//! are given before a rule runs (`Check::rules_in_force`) and the region
//! is cleared between checks, so no rule comes into force under a mark. A
//! rule with a condition is read by the decided procedures alone, which
//! read no mark.
//!
//! Time: the levels of the spine, once, then each step's own, and one
//! elimination for each node above the one a step gives. Marking a spine
//! whole is O(the levels marked), each level once while its mark holds,
//! and a level marked is told so in O(1): two spines compared level by
//! level cost their depth, with a rule in force on the head or none.
//! Space: the nodes, and an answer for each level marked.

use crate::rules::check::Check;
use crate::rules::run::{Run, Wrong};
use crate::rules::value::{
    Arguments, Elimination, Head, Mention, Neutral, ReadingStart, Since, Value,
};

/// The nodes of the spine of a neutral, from the lowest, which holds the
/// head, to the neutral itself, and where the steps over it began to
/// read, for the cell a step keeps (`Region::unfold_compared`). Only
/// `Check::spine` makes one.
pub(crate) struct Spine<U> {
    nodes: Vec<Neutral<U>>,
    since: Since,
}

impl<U: Copy> Spine<U> {
    /// The nodes, from the lowest.
    pub(crate) fn nodes(&self) -> &[Neutral<U>] {
        &self.nodes
    }

    /// The lowest node, which holds the head.
    pub(crate) fn lowest(&self) -> Neutral<U> {
        self.nodes[0]
    }

    /// The neutral the spine was asked of.
    pub(crate) fn top(&self) -> Neutral<U> {
        self.nodes[self.nodes.len() - 1]
    }
}

/// What a step gives: the value of the spine below the eliminations of
/// the nodes from `below` on, and the node whose value it is where that
/// node keeps it in its cell.
pub(crate) struct Stepped<U> {
    below: usize,
    value: Value<U>,
    kept: Option<Neutral<U>>,
}

impl<U: Copy> Stepped<U> {
    /// The value of the node at `at`, kept in its cell.
    pub(crate) fn kept(spine: &Spine<U>, at: usize, value: Value<U>) -> Self {
        Self {
            below: at + 1,
            value,
            kept: Some(spine.nodes[at]),
        }
    }

    /// The value of the spine below the eliminations of the nodes from
    /// `below` on, kept nowhere.
    pub(crate) fn given(below: usize, value: Value<U>) -> Self {
        Self {
            below,
            value,
            kept: None,
        }
    }
}

/// A call of a definition at the bottom of a spine: the node that applies
/// the node of its head alone (`head`), at `at` among the nodes.
pub(crate) struct DefinitionCalled<U> {
    pub(crate) at: usize,
    pub(crate) head: Neutral<U>,
    pub(crate) mention: Mention,
    pub(crate) arguments: Arguments,
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The call of a definition at the bottom of a spine, where there is
    /// one. O(1): it is the node above the lowest.
    pub(crate) fn definition_called(
        &self,
        spine: &Spine<R::Unknown>,
    ) -> Option<DefinitionCalled<R::Unknown>> {
        let (&head, &call) = (spine.nodes.first()?, spine.nodes.get(1)?);
        let node = self.state.region.neutrals[call.0];
        let lowest = self.state.region.neutrals[head.0];
        match (lowest.head, lowest.elimination, node.elimination) {
            (Head::Definition(mention), None, Some(Elimination::Apply(arguments))) => {
                Some(DefinitionCalled {
                    at: 1,
                    head,
                    mention,
                    arguments,
                })
            }
            _ => None,
        }
    }

    /// The spine of a neutral: the one loop over the nodes of a spine
    /// for a step. O(the levels).
    pub(crate) fn spine(&self, neutral: Neutral<R::Unknown>) -> Spine<R::Unknown> {
        let mut nodes = vec![neutral];
        let mut at = neutral;
        while let Some(of) = self.state.region.neutrals[at.0].of {
            nodes.push(of);
            at = of;
        }
        nodes.reverse();
        Spine {
            nodes,
            since: self.state.region.since(),
        }
    }

    /// What a step gave, eliminated again by the nodes above it.
    pub(crate) fn stepped_value(
        &mut self,
        spine: &Spine<R::Unknown>,
        stepped: Stepped<R::Unknown>,
    ) -> Result<Value<R::Unknown>, Wrong> {
        let Stepped {
            below,
            mut value,
            kept,
        } = stepped;
        if let Some(node) = kept {
            self.state.region.unfold_compared(node, value, spine.since);
        }
        for &node in &spine.nodes[below.min(spine.nodes.len())..] {
            if let Some(elimination) = self.state.region.neutrals[node.0].elimination {
                value = self.state.eliminate_value(&self.work, value, elimination)?;
            }
        }
        Ok(value)
    }

    /// The steps that open a neutral by comparing, in their one order
    /// (the top of the module). `Check::weak_head` and conversion both ask
    /// here, so the two open the same.
    pub(crate) fn compared_step(
        &mut self,
        neutral: Neutral<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let spine = self.spine(neutral);
        let steps: [Step<'s, R>; 7] = [
            |check, spine| check.cast_step(spine),
            |check, spine| check.held_call(spine, false),
            |check, spine| check.match_step(spine),
            |check, spine| check.equation_step(spine),
            |check, spine| check.checked_call(spine),
            |check, spine| check.operands_step(spine),
            |check, spine| check.repeated_step(spine),
        ];
        for step in steps {
            if let Some(stepped) = self.nested(|check| step(check, &spine))? {
                return Ok(Some(self.stepped_value(&spine, stepped)?));
            }
        }
        Ok(None)
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Keeps that a neutral is whole, with what was read since `start`
    /// (the top of the module): its caller found no step that opens it
    /// and asked the rules of it. Every level under it is whole with it
    /// but under a cast at the head, and is marked down to a level marked
    /// already. O(the levels marked).
    pub(crate) fn waits_whole(&mut self, neutral: Neutral<R::Unknown>, start: ReadingStart) {
        let whole = !matches!(self.state.region.neutrals[neutral.0].head, Head::Cast(_));
        let mut at = Some(neutral);
        while let Some(here) = at {
            if here != neutral && self.state.waits(&self.work, here, true) {
                break;
            }
            self.state.keep_waiting(&self.work, here, start, true);
            at = self.state.region.neutrals[here.0].of.filter(|_| whole);
        }
    }
}

/// A step of a rule that compares, over a spine.
type Step<'s, R> = fn(
    &mut Check<'s, R>,
    &Spine<<R as Run<'s>>::Unknown>,
) -> Result<Option<Stepped<<R as Run<'s>>::Unknown>>, Wrong>;
