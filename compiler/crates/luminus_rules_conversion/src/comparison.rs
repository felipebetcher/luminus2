//! Comparison: conversion, whether two values are one up to
//! computation, run as one machine over a stack of its own; the pairs it
//! leaves blocked and where two values differ; the unification of
//! indices; when two values of a `type` are one; and the levels of the
//! mentions two values compare.
//!
//! Cost: none here; each module states the cost of its part.

mod arguments;
pub mod level;
mod literals;
pub(crate) mod machine;
mod matches;
mod one_value;
mod opened;
pub mod questions;
pub mod readings;
mod spines;
mod stack;
pub mod undecided;
pub mod unify;
pub mod values_of;
mod waiting;
mod written;

// What the rules above run of these modules (`crate::rules_only`).
pub use level::LevelForRules;
pub use opened::OpenedForRules;
pub use questions::QuestionsForRules;
pub use readings::ReadingsForRules;
pub use undecided::UndecidedForRules;
pub use values_of::ValuesOfForRules;
