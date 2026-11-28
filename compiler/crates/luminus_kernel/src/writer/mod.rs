//! The writer of the block a check writes, and what writes through it
//! or searches for the proposer: quote, the rules that write a proof,
//! the ranks of levels and whether a lemma states a rule. Each is a
//! function of a check, which holds the writer as its block in work.

pub(crate) mod applied;
pub(crate) mod builder;
pub(crate) mod logged;
pub(crate) mod proof;
pub(crate) mod quote;
pub(crate) mod ranks;
pub(crate) mod rule_stands;
pub(crate) mod search;
pub(crate) mod writes;
