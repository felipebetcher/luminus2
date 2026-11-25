//! Sorts (`language/theory.md`, Universes): `c Type` at a level is a
//! value of `Type` one level up.

use luminus_rules::{Feature, Refusal, waits};

use crate::World;
use crate::features::answers::{Parts, answer};
use crate::features::{Here, evaluated, weak_head};
use crate::questions::Infer;
use crate::values::Node;
use crate::world::{Typed, Wrong};

pub struct Sorts;
impl Feature for Sorts {}

#[waits]
pub(crate) fn infer_sort<'w, 'b>(question: Infer, world: &'w World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let sort = evaluated(asked, (asked.context, asked.term), world).await?;
    let sort = weak_head(asked, sort, world).await?;
    let Node::Sort { level, .. } = world.store.node(sort) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let store = &world.store;
    let above = store.raised(level, 1);
    let type_ = store.value(Node::Sort {
        class: None,
        level: above,
    });
    answer(asked, (Parts::default(), type_), world).await
}
