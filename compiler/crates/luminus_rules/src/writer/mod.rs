//! What writes a term from values: quote, the rules that write beside the node
//! of a rule, a proof a proposer found, the call of the rules over values a
//! proposer asks, whether a lemma states a rule, and a value read one level
//! deep.

pub(crate) mod applied;
pub(crate) mod proof;
pub(crate) mod quote;
pub(crate) mod rule_stands;
pub(crate) mod shape;
pub(crate) mod writes;
