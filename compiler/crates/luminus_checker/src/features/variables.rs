//! Variables: a variable has the type its binder gave it, and runs what
//! the binder says to rule 6 (`actions.rs`).

use luminus_rules::{Feature, Refusal, rule};
use luminus_terms::{Form, Read};

use crate::World;
use crate::features::Here;
use crate::features::answers::{Event, Parts, answer, event};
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
    let parts = event(asked, (Parts::default(), Event::Variable(index)), world).await?;
    answer(asked, (parts, type_), world).await
}
