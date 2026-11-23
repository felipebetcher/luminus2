//! The rules every form has: a form no feature answers is refused with
//! what it is, and a form with no rule of its own for `Check` is checked
//! by inferring its type and fitting it where the type asked is. A type
//! given for a marked sort belongs to it by its class (`properties`).

use luminus_rules::{Refusal, require_that, rule};

use crate::World;
use crate::features::answers::{Parts, answer};
use crate::features::{checked_by_type, evaluated};
use crate::questions::{Check, Infer};
use crate::values::Node;
use crate::waiting::Budget;
use crate::world::{Asked, Typed, Wrong};

/// A form no feature answers yet.
#[rule]
pub(crate) fn unread<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    Err(world.fault(asked, Wrong::Unread(question.1)))
}

/// A term checked by its type (`checked_by_type`).
#[rule]
pub(crate) fn check_by_type<'b>(question: Check, world: &World<'b>) -> Result<Typed, Refusal> {
    checked_by_type(question, world).await
}

/// The value of `term`, in the source and the context of `at`: for the
/// rules a language that reads holes adds (`luminus_elaboration`).
#[rule]
pub fn value_at<'w, 'b>(
    at: Asked,
    term: luminus_terms::Term,
    world: &'w World<'b>,
) -> Result<crate::values::Value, Refusal> {
    let (_, value) = evaluated(at, Budget::new(), (at.context, term), world).await?;
    Ok(value)
}

/// What `at` answers where its term is of `type_` and uses nothing: a part
/// that stands where nothing runs.
#[rule]
pub fn typed_alone<'b>(
    at: Asked,
    type_: crate::values::Value,
    world: &World<'b>,
) -> Result<Typed, Refusal> {
    answer(at, (Parts::default(), type_), world).await
}

/// That `left` and `right` are one, at the context of `at`: a computation
/// its caller requires (`require_that`), whose faults are placed at `at`.
pub fn same_at<'w>(
    world: &'w World<'_>,
    at: Asked,
    (left, right): (crate::values::Value, crate::values::Value),
) -> impl luminus_rules::Rule<()> + 'w {
    world.same_as(at, (at.context, left, right))
}

/// That two solutions of one hole are one (`luminus_rules::Equation`):
/// two terms at one scope, read there, are the same value; two kinds are
/// one kind. Two scopes apart, or a term and a kind, refuse.
#[rule]
pub fn same_solutions<'w, 'b>(
    (first, second): (crate::holes::Solved, crate::holes::Solved),
    world: &'w World<'b>,
) -> Result<(), Refusal> {
    use crate::holes::Solution;
    let apart = || world.block_fault(None, Wrong::Malformed);
    match (world.solution(first), world.solution(second)) {
        (Solution::Kind(one), Solution::Kind(other)) if one == other => Ok(()),
        (Solution::Scoped(one, scope), Solution::Scoped(other, other_scope))
            if scope == other_scope =>
        {
            let at = world.asked_at(scope, one);
            let one = value_at(at, one, world).await?;
            let other = value_at(at, other, world).await?;
            require_that(same_at(world, at, (one, other))).await;
            Ok(())
        }
        _ => Err(apart()),
    }
}

/// The member at the head of `type_`, read at its weak head where `at`
/// stands, with the source it is of, where the head is a `type` applied
/// to its arguments; none otherwise. A head that is a hole waits on it.
#[rule]
pub fn type_former<'w, 'b>(
    at: Asked,
    type_: crate::values::Value,
    world: &'w World<'b>,
) -> Result<Option<crate::values::Global>, Refusal> {
    let (_, head) = crate::features::weak_head(at, Budget::new(), type_, world).await?;
    Ok(match world.store.node(head) {
        Node::Rigid { global, .. } => Some(global),
        _ => None,
    })
}

impl World<'_> {
    /// The block a source of another block reads, where it is one.
    pub fn imported_block(
        &self,
        source: crate::values::Source,
    ) -> Option<&std::sync::Arc<luminus_terms::Block>> {
        match source {
            crate::values::Source::Imported(held) => Some(self.store.held(held)),
            _ => None,
        }
    }
}
