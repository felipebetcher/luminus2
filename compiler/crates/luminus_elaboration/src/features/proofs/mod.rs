//! Proofs the source leaves out (`language/proofs.md`): a decided hole
//! (`decided.rs`) and the deciders it runs, a type's one value
//! (`one_value.rs`), cases (`cases.rs`), decided equality (`closure.rs`),
//! a fact of function type applied (`facts_applied.rs`), the facts of the
//! views (`views.rs`); and a hypothesis in scope (`hypothesis.rs`,
//! `language/syntax.md`, A proposition left out).

use luminus_rules::{Feature, Rules, Within};

use crate::Elaborating;

pub(crate) mod cases;
pub(crate) mod closure;
pub(crate) mod decided;
pub(crate) mod facts_applied;
pub(crate) mod hypothesis;
pub(crate) mod one_value;
pub(crate) mod views;

/// The feature of the proofs the source leaves out.
pub struct Proofs;
impl Feature for Proofs {}

/// `feature` with the rules of the proofs the source leaves out.
pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Proofs, R>,
) -> Within<'w, Elaborating<'b>, Proofs, impl Rules<'w, Elaborating<'b>>> {
    feature
        .choose(decided::decided)
        .choose(decided::not_proved)
        .choose(hypothesis::from_hypothesis)
}
