//! Mentions: a member of the block or of another, of the type its
//! declaration states, read under the mention's instance. A mention of
//! an action gives a reason to be one (`actions.rs`).

use luminus_rules::Root;
use luminus_rules::{Feature, Refusal, rule};
use luminus_terms::Form;

use crate::World;
use crate::features::answers::{Event, Parts, answer, event};
use crate::features::{Here, computed};
use crate::member_facts::declaration_of;
use crate::questions::Infer;
use crate::values::{Environment, Instance};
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
    let Form::Mention(target, site) = world.source(asked.source).form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let reader = here.reader();
    let (global, instance) = reader.global(asked.source, Instance::OWN, target, site);
    let (declaration, source) = declaration_of(reader.clock, global, world)
        .await?
        .map_err(|wrong| here.refuse(wrong))?
        .ok_or_else(|| here.refuse(Wrong::Undeclared))?;
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin({
            reader.in_run(region).evaluate(
                source,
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
