//! The rules of each form, each written once, and what crosses between a rule
//! and its driver: `Typed`, `Expected`, the steps, the brackets, the driver of
//! a finished term, the open entries a rule makes and gives, what may not end,
//! the mentions termination logs, comparisons owed, and a value written back
//! as a term (quote, and the reading of a value one level deep it uses).

pub(crate) mod asked;
pub(crate) mod binders;
pub(crate) mod brackets;
pub(crate) mod call;
pub(crate) mod cell_views;
pub(crate) mod cells;
pub(crate) mod decided;
pub(crate) mod divided;
pub(crate) mod entries;
pub(crate) mod equality;
pub(crate) mod forms;
pub(crate) mod holds;
pub(crate) mod join;
pub(crate) mod keys;
pub(crate) mod known;
pub(crate) mod layer;
pub(crate) mod matching;
pub(crate) mod memos;
pub(crate) mod numbers;
pub(crate) mod owed;
pub(crate) mod parts;
pub(crate) mod proposition;
pub(crate) mod quote;
pub(crate) mod search;
pub(crate) mod shape;
pub(crate) mod tags;
pub(crate) mod termination;
pub(crate) mod typed;
pub(crate) mod verdict;
pub(crate) mod waiting;
pub(crate) mod writes;
