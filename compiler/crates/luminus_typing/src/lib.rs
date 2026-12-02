//! The rules of each form, each written once, and what crosses between a rule
//! and its driver: `Typed`, `Expected`, the steps, the brackets, the driver of
//! a finished term, the open entries a rule makes and gives, what may not end,
//! the mentions termination logs, comparisons owed, and a value written back
//! as a term (quote, and the reading of a value one level deep it uses).
//!
//! The fourth layer of the rules (`compiler/architecture.md`, Who runs
//! the rules): it holds the layer of the count beneath (`layer.rs`,
//! `Typing`). What a rule hands its driver, `Typed`, `Expected` and the
//! steps, is made in this crate alone: their fields and their makers are
//! private to it, so a crate above has one only from a rule.

// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

pub mod asked;
pub mod binders;
pub mod brackets;
pub mod call;
pub mod cell_views;
pub mod cells;
pub mod decided;
pub mod declarations;
pub mod divided;
pub mod entries;
pub mod equality;
pub mod for_rules;
pub mod forms;
pub mod holds;
pub mod in_attempt;
pub mod join;
pub mod keys;
pub mod known;
pub mod layer;
pub mod main_type;
pub mod matching;
pub mod memos;
pub mod numbers;
pub mod owed;
pub mod parts;
pub mod proposition;
pub mod quote;
pub mod search;
pub mod shape;
pub mod tags;
pub mod termination;
pub mod typed;
pub mod verdict;
pub mod waiting;
pub mod writes;

pub(crate) use luminus_values::{evaluate, value};
