//! Sorts (`language/theory.md`, Universes): `c Type` at a level is a
//! value of `Type` one level up.

use luminus_rules::{Feature, Refusal, rule};

use crate::World;
use crate::evaluate::Budget;
use crate::features::Here;
use crate::questions::Infer;
use crate::values::{LevelAtom, Node};
use crate::world::{Typed, Wrong};

pub struct Sorts;
impl Feature for Sorts {}

#[rule]
pub(crate) fn infer_sort<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let mut budget = Budget::new();
    let sort = here.evaluate(&mut budget, asked.context, asked.term)?;
    let Node::Sort { level, .. } = world.store.node(sort) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let store = &world.store;
    let above = store.level(
        store
            .atoms(level)
            .iter()
            .map(|atom| LevelAtom {
                at: atom.at,
                steps: atom.steps + 1,
            })
            .collect(),
    );
    Ok(here.typed(store.value(Node::Sort {
        class: None,
        level: above,
    })))
}
