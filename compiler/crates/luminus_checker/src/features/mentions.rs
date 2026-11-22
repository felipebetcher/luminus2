//! Mentions: a member of the block or of another, of the type its
//! declaration states, read under the mention's instance. A mention of
//! an action gives a reason to be one (`actions.rs`).

use luminus_rules::Root;
use luminus_rules::{Feature, Refusal, rule};
use luminus_terms::{Form, Read};

use crate::World;
use crate::features::answers::{Event, Parts, answer, event};
use crate::features::{Here, computed};
use crate::questions::Infer;
use crate::values::{Environment, Instance, Source};
use crate::waiting::Budget;
use crate::world::{Typed, Wrong};

pub struct Mentions;
impl Feature for Mentions {}

#[rule]
pub(crate) fn infer_mention<'w, 'b>(
    question: Infer,
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Mention(target, site) = world.block.form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let reader = here.reader();
    let (global, instance) = reader.global(Source::Work, Instance::OWN, target, site);
    let declaration = reader
        .declaration(global)
        .ok_or_else(|| here.refuse(Wrong::Undeclared))?;
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin({
            reader.in_run(region).evaluate(
                global.source,
                instance,
                Environment::EMPTY,
                declaration.type_(),
            )
        })
    };
    let (_, type_) = computed(asked, Budget::new(), step, world).await?;
    let mention = Event::Mention { global, type_ };
    let parts = event(asked, (Parts::default(), mention), world).await?;
    answer(asked, (parts, type_), world).await
}
