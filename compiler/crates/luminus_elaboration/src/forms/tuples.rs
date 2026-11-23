//! Tuple types and tuples (`language/syntax.md`, Tuple types).
//!
//! - **A tuple type** is a tuple type over its binders, written as a
//!   function type's are (`binders`): a type hole for each, under the
//!   binders before it, and its default.
//!
//! Time: O(the binders), a hole for each.

use luminus_checker::Wrong;
use luminus_rules::{Acting, Array, Feature, Refusal, Rules, Within, waits};
use luminus_syntax::Expression;

use crate::Elaborating;
use crate::forms::{at, binders, node_kinds, written};
use crate::holes::Elaborate;

pub struct Tuples;
impl Feature for Tuples {}

node_kinds!(Tuples: TupleTypeForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Tuples, R>,
) -> Within<'w, Elaborating<'b>, Tuples, impl Rules<'w, Elaborating<'b>>> {
    feature.perform_for::<TupleTypeForm, _, _, _>(tuple_type)
}

#[waits]
pub(crate) fn tuple_type<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Expression::TupleType { binders: nodes } = at.statement.expression(at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let nodes = Array::of(nodes, world);
    let (binders, _, _) = binders((at, acting), nodes, (at.scope, at.locals), world).await?;
    let term = world.world.growing().tuple_type(binders.read(world));
    written(at, term, acting, world).await
}
