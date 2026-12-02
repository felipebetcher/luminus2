//! Weak head, conversion and what it leaves blocked, the rules of computation
//! in force, the steps a comparison opens (equations, casts, rows of `Equal`,
//! layout, rep, floats), the reading of numbers, and what conversion asks of
//! a type (the walk, the class, what can be built, the judgments, levels).
//! It is one knot: each of these calls weak head or conversion back.
//!
//! The second layer of the rules (`compiler/architecture.md`, Who runs
//! the rules): it holds the layer of work beneath (`layer.rs`,
//! `Converting`), and knows nothing of the count, of typing or of a
//! statement.

// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

pub mod addresses;
pub mod arithmetic;
pub mod atom_keys;
pub mod built;
pub mod calls;
pub mod cast;
pub mod checked;
pub mod class;
pub mod computation;
pub mod constructors;
pub mod convert;
pub mod equality;
pub mod equation;
pub mod floats;
pub mod for_rules;
pub mod goals;
pub mod judgment;
pub mod kinds;
pub mod known;
pub mod layer;
pub mod layout;
pub mod layout_node;
pub mod level;
pub mod memos;
pub mod mentions;
pub mod numbers;
pub mod proposition;
pub mod reading;
pub mod rep;
pub mod sites;
pub mod spine;
pub mod telescope;
pub mod undecided;
pub mod unify;
pub mod values_of;
pub mod walk;
pub mod weak_head;

pub(crate) use luminus_values::{answers, enumerations, evaluate, reads, value};
