//! What only a check that writes a block with unknowns reaches: the
//! writer of the block, the rules that need it, quote, and what a
//! proposer searches for, the ranks of levels and whether a lemma states
//! a rule. Each is a function of a check whose work is the `Writer`, and
//! reaches it through the work (`typed.rs`, `Work`). `Kernel::admit`
//! reaches none of it: its work is `Frozen`, and no file of `rules/` or
//! `oracle/` names the writer but the arm of the work
//! (`luminus_cli/tests/structure.rs`).

pub(crate) mod applied;
pub(crate) mod builder;
pub(crate) mod logged;
pub(crate) mod proof;
pub(crate) mod quote;
pub(crate) mod ranks;
pub(crate) mod rule_stands;
pub(crate) mod search;
pub(crate) mod writes;
