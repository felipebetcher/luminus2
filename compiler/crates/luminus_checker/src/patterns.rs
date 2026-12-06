//! Patterns: a `match` and its scrutinee (`matches.rs`); the rows of a
//! `match` and of a binding by a pattern (`rows.rs`), written as one tree
//! (`tree.rs`), with a body reached on several paths (`shared_bodies.rs`)
//! and a binding with sides (`sides.rs`); the proof a `match` on a class
//! of a quotient owes (`quotient.rs`); a `match` on an address
//! (`tags.rs`); and a `match` on a proof written as a cast (`casts.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod casts;
pub(crate) mod matches;
pub(crate) mod quotient;
pub(crate) mod rows;
pub(crate) mod shared_bodies;
pub(crate) mod sides;
pub(crate) mod tags;
pub(crate) mod tree;
