//! What only a check that writes a block with unknowns reaches: the
//! writer of the block, the rules that need it, quote, and what a
//! proposer searches for, the ranks of levels and whether a lemma states
//! a rule. Each is a function of a check whose unknowns are the writer's
//! (`Run<Unknown = Unknown>`), whose work is the `Writer`.
//! `Kernel::admit` reaches none of it, by type: its unknowns are `Never`,
//! and its work is `Frozen`.

pub(crate) mod applied;
pub(crate) mod builder;
pub(crate) mod logged;
pub(crate) mod proof;
pub(crate) mod quote;
pub(crate) mod ranks;
pub(crate) mod rule_stands;
pub(crate) mod search;
pub(crate) mod writes;
