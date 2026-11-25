//! Variables: a variable has the type its binder gave it, and runs what
//! the binder says to rule 6 (`actions.rs`).

use luminus_rules::{Feature, Refusal, region, waits};
use luminus_terms::Form;

use crate::World;
use crate::features::Here;
use crate::features::answers::{Event, Parts, answer, event};
use crate::questions::Infer;
use crate::world::{Typed, Wrong};

pub struct Variables;
impl Feature for Variables {}

#[waits]
pub(crate) fn infer_variable<'w, 'b>(
    question: Infer,
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked).in_run(region().await);
    let Form::Variable(index) = world.source(asked.source).form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let join = here.reader().join_point((asked.source, asked.term)).await;
    if join.map_err(|wrong| here.refuse(wrong))?.is_some() {
        return Err(here.refuse(Wrong::JoinPoint));
    }
    let type_ = world
        .type_of(asked.context, index)
        .ok_or_else(|| here.refuse(Wrong::Malformed))?;
    let parts = event(asked, (Parts::default(), Event::Variable(index)), world).await?;
    answer(asked, (parts, type_), world).await
}
