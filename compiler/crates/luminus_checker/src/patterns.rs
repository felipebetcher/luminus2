//! Patterns: a `match` and its scrutinee (`matches.rs`), the rows of a `match` and of a binding by a pattern, written
//! as one tree (`rows.rs`); a `match` on an address (`tags.rs`); and a
//! `match` on a proof written as a cast (`casts.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod casts;
pub(crate) mod matches;
pub(crate) mod rows;
pub(crate) mod tags;
