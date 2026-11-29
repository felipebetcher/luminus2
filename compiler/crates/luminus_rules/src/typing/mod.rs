//! The rules of each form, each written once, and what crosses between a rule
//! and its driver: `Typed`, `Expected`, the steps, the brackets, the driver of
//! a finished term, the open entries a rule makes and gives, what may not end,
//! the mentions termination logs, and comparisons owed.

pub(crate) mod asked;
pub(crate) mod binders;
pub(crate) mod call;
pub(crate) mod cell_views;
pub(crate) mod cells;
pub(crate) mod decided;
pub(crate) mod divided;
pub(crate) mod entries;
pub(crate) mod forms;
pub(crate) mod holds;
pub(crate) mod join;
pub(crate) mod matching;
pub(crate) mod numbers;
pub(crate) mod owed;
pub(crate) mod parts;
pub(crate) mod proposition;
pub(crate) mod search;
pub(crate) mod tags;
pub(crate) mod termination;
pub(crate) mod typed;
