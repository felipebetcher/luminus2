//! What only a run that writes a block with unknowns reaches: the writer
//! of the block, the rules that need it (`Writes`), quote, and what a
//! proposer searches for, the ranks of levels and whether a lemma states
//! a rule. `Kernel::admit` reaches none of it, by type: its run is no
//! `Writes`, and its `Writing` is `Reads`.

pub(crate) mod applied;
pub(crate) mod builder;
pub(crate) mod proof;
pub(crate) mod quote;
pub(crate) mod ranks;
pub(crate) mod rule_stands;
pub(crate) mod search;
pub(crate) mod writes;
