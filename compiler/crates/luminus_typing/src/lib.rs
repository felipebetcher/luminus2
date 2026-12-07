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
//!
//! Its modules stand in four folders, one for each concept:
//! `kernel/`, what every rule reads and makes; `cells/`, the rules of
//! memory cells; `forms/`, the rules of the calculus; and `finished/`, the
//! driver of a finished term. `for_rules.rs` is the door of the whole
//! layer.
//!
//! tidy(costless): the modules of the crate
//!
//! tidy(scope ends): the rules, whose every walk ends

pub mod cells;
mod finished;
pub mod for_rules;
pub mod forms;
pub mod kernel;

// The paths other crates name a module by.
pub use cells::{divided, tags, views as cell_views};
pub use forms::{binders, call, declarations, equality, join, matching};
pub use kernel::readback::{quote, shape, writes};
pub use kernel::steps::{brackets, in_attempt, owed, parts, waiting};
pub use kernel::termination::{self, holds};
pub use kernel::{entries, layer, search, typed};

pub(crate) use luminus_values::{evaluate, value};
