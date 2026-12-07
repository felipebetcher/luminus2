//! The driver of a finished term: the walk that hands each part of a term
//! the rules wrote to the rule of its form (`walk.rs`), and the check of a
//! term given whole, which the entries ask of it (`given.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod given;
pub(crate) mod walk;
