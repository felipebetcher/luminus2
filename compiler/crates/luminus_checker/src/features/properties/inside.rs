//! A mark written before a type anywhere but at the head of the type of a
//! binder or of a declaration (`language/theory.md`, Where marks are
//! written): inside a larger type, or at the head of a result. It leaves
//! no trace in the term, which is the type it stands on, so whoever reads
//! the source asks this of that type. The mark stands on a type, and it
//! changes nothing: the class of the type holds a value as the mark does,
//! at every instance (`Fit::Unchanged`). Otherwise it is LUS2018:
//! `Option(ghost u64)` would run its payload or make `ghost u64` a type.
//!
//! Time: the type of the term, its value, and its class.

use luminus_rules::{Question, Refusal, ValueId, ask, region, require, waits};
use luminus_structures::Handle;
use luminus_terms::Class;

use super::{Fit, Properties};
use crate::World;
use crate::features::Here;
use crate::world::{Asked, Wrong};

/// That the mark `Class`, written before the type `Asked` asks of, changes
/// nothing.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct MarkInside(pub(crate) Handle<(Handle<Asked>, Class)>);

impl luminus_rules::Value for MarkInside {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> MarkInside {
        MarkInside(Handle::of(id))
    }
}

impl Question for MarkInside {
    type Answer = ();
    type Owner = Properties;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

impl World<'_> {
    /// That `mark`, written before the type `at` asks of, anywhere but at
    /// the head of the type of a binder or of a declaration, changes
    /// nothing.
    pub fn mark_inside(&self, at: Asked, mark: Class) -> MarkInside {
        MarkInside(self.properties.inside.intern((self.asked.intern(at), mark)))
    }
}

#[waits]
pub(crate) fn mark_inside<'w, 'b>(
    question: MarkInside,
    world: &'w World<'b>,
) -> Result<(), Refusal> {
    let (at, mark) = *world.properties.inside.get(question.0);
    let at = world.asked(at);
    let typed = ask(world.infer(at)).await?;
    let here = Here::new(world, at).in_run(region().await);
    // A mark before what is no type stands where no class does.
    let sorted = here.sort_level(world.type_found(typed)).await;
    sorted.map_err(|wrong| match wrong {
        Wrong::NotAType => here.refuse(Wrong::MarkDoesNotFit),
        wrong => here.refuse(wrong),
    })?;
    let type_ = here.evaluate(at.context, at.term).await;
    let type_ = type_.map_err(|wrong| here.refuse(wrong))?;
    require(
        world.fits(at, type_, at.context, Fit::Unchanged(mark)),
        &[],
        (),
    )
    .await;
    Ok(())
}
