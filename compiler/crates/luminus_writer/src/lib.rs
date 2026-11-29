//! What writes for whoever proposes: the solution of an unknown, a proof a
//! proposer found, the call of the rules over values a proposer asks, and
//! whether a lemma states a rule.
//!
//! The fifth layer of the rules (`compiler/architecture.md`, Who runs
//! the rules): it holds the layer of typing beneath (`layer.rs`,
//! `Writing`) and keeps no state of its own; it makes no `Typed` but by
//! the rules of `luminus_typing`, and knows nothing of the end of a
//! statement or of a block.

pub mod applied;
pub mod for_rules;
pub mod layer;
pub mod proof;
pub mod rule_stands;
pub mod writes;

pub(crate) use luminus_values::value;
