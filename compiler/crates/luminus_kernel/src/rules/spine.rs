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
//! Time: the levels of the spine, once, then each step's own, and one
//! elimination for each node above the one a step gives. Space: the
//! nodes.

use crate::rules::check::Check;
use crate::rules::run::{Run, Wrong};
use crate::rules::value::{Arguments, Elimination, Head, Mention, Neutral, Since, Value};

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

/// A step of a rule that compares, over a spine.
type Step<'s, R> = fn(
    &mut Check<'s, R>,
    &Spine<<R as Run<'s>>::Unknown>,
) -> Result<Option<Stepped<<R as Run<'s>>::Unknown>>, Wrong>;
