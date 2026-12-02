//! What writes for whoever proposes: the solution of an unknown, a proof a
//! proposer found, the call of the rules over values a proposer asks, and
//! whether a lemma states a rule.
//!
//! The fifth layer of the rules (`compiler/architecture.md`, Who runs
//! the rules): it holds the layer of typing beneath (`layer.rs`,
//! `Writing`) and keeps no state of its own; it makes no `Typed` but by
//! the rules of `luminus_typing`, and knows nothing of the end of a
//! statement or of a block.

// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

pub mod applied;
pub mod for_rules;
pub mod layer;
pub mod proof;
pub mod rule_stands;
/// What the admission of a block hands its driver of a lemma's rule; the
/// question itself only the rules ask (`rule_stands`).
pub use rule_stands::{Rank, RuleRefused, Stood};
pub mod writes;

pub(crate) use luminus_values::value;
