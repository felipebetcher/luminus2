//! The block in work and what every rule shares: the writer of the block, its
//! open entries, the rows and the rules of computation in force, the answers
//! and refusals of a rule, the memos, and the check of a certificate.

pub(crate) mod builder;
pub(crate) mod certificate;
pub(crate) mod entries;
pub(crate) mod memos;
pub(crate) mod rules_in_force;
pub(crate) mod run;
pub(crate) mod stated;
