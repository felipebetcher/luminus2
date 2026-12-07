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
//! ones (`held.rs`, `held_call`); a `match` on a proof by its indices
//! (`case_on_proof.rs`); a call of a declared function whose result names
//! its value (`equation.rs`); a call of a function the checker runs
//! (`constant.rs`); a call of a function the rules compute whose operand
//! one of those opens (`operands.rs`, `operands_step`); and an array that
//! repeats an item a count that was no closed number as it stood
//! (`operands.rs`, `repeated_step`). Each reads the weak head of a type,
//! which may come back here.
//!
//! No step reads a spine of calls and projections whose head is a
//! variable or an unknown (`State::waits_on_its_head`): a step added that
//! does takes that function with it.
//!
//! **Whole.** A neutral is whole where nothing opens it: evaluation
//! leaves it waiting, no step here opens it, and no rule of computation
//! reads it (`rules_of_computation.rs`). The question is asked of a neutral at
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
//! The mark is a waiting answer, kept with what its reading read
//! (`State::keep_waiting`). One whose reading read no refinement, no
//! unknown not solved and no member of the block in work is the node's
//! own, as its cell is (`Region::keep_waits`), under every tuning: a
//! spine compared at each level, asked again of a node it marked, would
//! walk the spine again each time. Any other is an answer of the region
//! (`Region::stuck`, `answers.rs`), the shortcut: it hangs on each unknown
//! the reading met, and solving one drops it; it is dropped where a
//! refinement it read ends or the position moves where it read a member
//! of the block in work. Neither is read under a refinement that came in
//! after it, which may give the head, or an argument a rule matches, a
//! value. The rules in force do not change while a check runs: the
//! check is made with them (`Check::new`, `InForceForBlock`) and the region
//! is cleared between checks, so no rule comes into force under a mark. A
//! rule with a condition is read by the decided procedures alone, which
//! read no mark.
//!
//! Time: the levels of the spine, once, then each step's own, and one
//! elimination for each node above the one a step gives. Marking a spine
//! whole is O(the levels marked), each level once while its mark holds,
//! and a level marked is told so in O(1): two spines compared level by
//! level cost their depth, with a rule in force on the head or none.
//! Space: the nodes, and for each level marked a word on its node or an
//! answer.

use crate::layer::Converting;
use crate::value::{Arguments, Elimination, Head, Mention, Neutral, ReadingStart, Since, Value};
use luminus_work::layer::Nesting;
use luminus_work::run::Wrong;

/// The nodes of the spine of a neutral, from the lowest, which holds the
/// head, to the neutral itself, and where the steps over it began to
/// read, for the cell a step keeps (`Region::unfold_compared`). Only
/// `Check::spine` makes one.
pub(crate) struct Spine {
    nodes: Vec<Neutral>,
    since: Since,
}

impl Spine {
    /// The nodes, from the lowest.
    pub(super) fn nodes(&self) -> &[Neutral] {
        &self.nodes
    }

    /// The lowest node, which holds the head.
    pub(super) fn lowest(&self) -> Neutral {
        self.nodes[0]
    }

    /// The neutral the spine was asked of.
    pub(super) fn top(&self) -> Neutral {
        self.nodes[self.nodes.len() - 1]
    }
}

/// What a step gives: the value of the spine below the eliminations of
/// the nodes from `below` on, and the node whose value it is where that
/// node keeps it in its cell.
pub(super) struct Stepped {
    below: usize,
    value: Value,
    kept: Option<(Neutral, Keeping)>,
}

/// How a step's value is kept in the cell of its node.
#[derive(Clone, Copy)]
enum Keeping {
    /// Resting on the refinements in force (`Region::unfold_compared`).
    Compared,
    /// For as long as what it read holds (`Region::keep_computed`).
    Computed,
}

impl Stepped {
    /// The value of the node at `at`, kept in its cell.
    pub(super) fn kept(spine: &Spine, at: usize, value: Value) -> Self {
        Self {
            below: at + 1,
            value,
            kept: Some((spine.nodes[at], Keeping::Compared)),
        }
    }

    /// The value of the node at `at`, computed by a rule: kept in its cell
    /// for as long as what the rule read holds, so it is one value
    /// wherever the node is read.
    pub(super) fn computed(spine: &Spine, at: usize, value: Value) -> Self {
        Self {
            below: at + 1,
            value,
            kept: Some((spine.nodes[at], Keeping::Computed)),
        }
    }

    /// The value of the spine below the eliminations of the nodes from
    /// `below` on, kept nowhere.
    pub(super) fn given(below: usize, value: Value) -> Self {
        Self {
            below,
            value,
            kept: None,
        }
    }
}

/// A call of a definition at the bottom of a spine: the node that applies
/// the node of its head alone (`head`), at `at` among the nodes.
pub(crate) struct DefinitionCalled {
    pub(super) at: usize,
    pub(super) head: Neutral,
    pub(crate) mention: Mention,
    pub(crate) arguments: Arguments,
}

impl<'s> Converting<'_, 's> {
    /// The call of a definition at the bottom of a spine, where there is
    /// one. O(1): it is the node above the lowest.
    pub(crate) fn definition_called(&self, spine: &Spine) -> Option<DefinitionCalled> {
        let (&head, &call) = (spine.nodes.first()?, spine.nodes.get(1)?);
        let node = self.machine.region()[call];
        let lowest = self.machine.region()[head];
        match (lowest.head(), lowest.elimination(), node.elimination()) {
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
    // tidy(decides spine_step): the one walk of a spine for the steps of a rule that compares
    pub(crate) fn spine(&self, neutral: Neutral) -> Spine {
        let mut nodes = vec![neutral];
        let mut at = neutral;
        while let Some(of) = self.machine.region()[at].of() {
            nodes.push(of);
            at = of;
        }
        nodes.reverse();
        Spine {
            nodes,
            since: self.machine.region().since(),
        }
    }

    /// What a step gave, eliminated again by the nodes above it.
    pub(super) fn stepped_value(
        &mut self,
        spine: &Spine,
        stepped: Stepped,
    ) -> Result<Value, Wrong> {
        let Stepped {
            below,
            mut value,
            kept,
        } = stepped;
        match kept {
            Some((node, Keeping::Compared)) => {
                self.machine
                    .values()
                    .unfold_compared(node, value, spine.since);
            }
            Some((node, Keeping::Computed)) => {
                self.machine
                    .values()
                    .keep_computed(node, value, spine.since);
            }
            None => {}
        }
        for &node in &spine.nodes[below.min(spine.nodes.len())..] {
            if let Some(elimination) = self.machine.region()[node].elimination() {
                value = self
                    .machine
                    .eliminate_value(self.writer, value, elimination)?;
            }
        }
        Ok(value)
    }

    /// The steps that open a neutral by comparing, in their one order
    /// (the top of the module). `Check::weak_head` and conversion both ask
    /// here, so the two open the same.
    pub(crate) fn compared_step(&mut self, neutral: Neutral) -> Result<Option<Value>, Wrong> {
        let spine = self.spine(neutral);
        let steps: [Step<'s>; 7] = [
            |check, spine| check.cast_step(spine),
            |check, spine| check.held_call(spine, false),
            |check, spine| check.case_step(spine),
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

impl<'s> Converting<'_, 's> {
    /// Keeps that a neutral is whole, with what was read since `start`
    /// (the top of the module): its caller found no step that opens it
    /// and asked the rules of it. Every level under it is whole with it
    /// but under a cast at the head, and is marked down to a level marked
    /// already. O(the levels marked).
    pub(crate) fn waits_whole(&mut self, neutral: Neutral, start: ReadingStart) {
        let whole = self.machine.region()[neutral].head().cast().is_none();
        let mut at = Some(neutral);
        while let Some(here) = at {
            if here != neutral && self.machine.waits(self.writer, here, true) {
                break;
            }
            self.machine.keep_waiting(self.writer, here, start, true);
            at = self.machine.region()[here].of().filter(|_| whole);
        }
    }
}

/// A step of a rule that compares, over a spine.
type Step<'s> = fn(&mut Converting<'_, 's>, &Spine) -> Result<Option<Stepped>, Wrong>;
