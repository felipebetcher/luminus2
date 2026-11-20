//! Mentions: a member of the block or of another, of the type its
//! declaration states, read under the mention's instance. A mention of
//! an action gives a reason to be one (`actions.rs`).

use luminus_rules::{Feature, Refusal, rule};
use luminus_terms::{Form, Kind, Read};

use crate::World;
use crate::evaluate::Budget;
use crate::features::termination::{self, Reaching};
use crate::features::uses::Uses;
use crate::features::{Here, actions};
use crate::questions::Infer;
use crate::values::{Environment, Instance, Node, Source};
use crate::world::{Typed, Wrong};

pub struct Mentions;
impl Feature for Mentions {}

#[rule]
pub(crate) fn infer_mention<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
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
    let mut budget = Budget::new();
    let type_ = reader
        .evaluate(
            &mut budget.work(),
            global.source,
            instance,
            Environment::EMPTY,
            declaration.type_(),
        )
        .map_err(|wrong| here.refuse(wrong))?;
    let (reached, held) = termination::mentioned(here, &mut budget, global, type_)?;
    // What it runs comes before the mention, which a call reads last.
    let acting = actions::mentioned(asked, (global, type_), world).await?;
    let mut reaching = Reaching::default();
    reaching.add_reached(world, acting);
    reaching.add_reached(world, reached);
    // A mention of an erased function stands only where no value must
    // exist (`uses.rs`).
    let erased = !here.uncounted()
        && matches!(
            world.store.node(here.weak_head(&mut budget, type_)?),
            Node::FunctionType {
                kind: Kind::Erased,
                ..
            }
        );
    let uses = match erased {
        true => world.erased_function_uses(asked.term),
        false => Uses::default(),
    };
    Ok(here.typed_counted(type_, reaching, held, uses))
}
