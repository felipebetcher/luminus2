//! Variables: a variable has the type its binder gave it, and runs what
//! the binder says to rule 6 (`actions.rs`).

use luminus_rules::{Feature, Refusal, rule};
use luminus_terms::{Form, Read};

use crate::World;
use crate::features::Here;
use crate::features::termination::Reaching;
use crate::features::uses::Uses;
use crate::questions::Infer;
use crate::world::{Typed, Wrong};

pub struct Variables;
impl Feature for Variables {}

#[rule]
pub(crate) fn infer_variable<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Variable(index) = world.block.form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    if crate::features::sequences::join_point(world, asked.context, asked.term).is_some() {
        return Err(here.refuse(Wrong::JoinPoint));
    }
    let type_ = world
        .type_of(asked.context, index)
        .ok_or_else(|| here.refuse(Wrong::Malformed))?;
    // A binding is transparent: its name holds what its value held.
    let held = world.held_in(asked.context, index);
    // What flows out of it is the variable, where something is counted.
    let uses = match here.uncounted() {
        true => Uses::default(),
        false => world.variable_uses(world.depth(asked.context) - 1 - index, asked.term),
    };
    let mut reaching = Reaching::default();
    reaching.add_reached(world, here.variable_acting(index));
    Ok(here.typed_counted(type_, reaching, held, uses))
}
