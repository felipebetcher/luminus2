//! The feature that owns `Elaborate`, what a node of the source is
//! written as (`holes.rs`): each other feature performs it for the forms
//! it owns, by their kind (`features/mod.rs`, `NodeForm::kind`), and its
//! own rule, for any other kind, is its default: a form no function reads
//! yet is refused with its name (`Wrong::Unwritten`), which the measure
//! counts apart.
//!
//! Time: O(1) for each node it refuses.

use luminus_checker::Wrong;
use luminus_rules::{Acting, Feature, Refusal, Rules, Within, waits};

use crate::Elaborating;
use crate::features::at;
use crate::holes::Elaborate;

/// The feature that owns `Elaborate`: what a node is written as.
pub struct Forms;
impl Feature for Forms {}

/// The nodes of a form no function reads yet: no function is for them.
pub struct UnwrittenForm;

/// `feature` with the default of `Elaborate`.
pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Forms, R>,
) -> Within<'w, Elaborating<'b>, Forms, impl Rules<'w, Elaborating<'b>>> {
    feature.perform(unwritten)
}

/// A form no function reads yet: refused with its name.
#[waits]
pub(crate) fn unwritten<'w, 'b>(
    action: Elaborate,
    _: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    Err(at.fault(world, Wrong::Unwritten(action.form.name())))
}
