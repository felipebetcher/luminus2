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
//! driver of a finished term.
//!
//! tidy(costless): the modules of the crate
//!
//! tidy(scope ends): the rules, whose every walk ends

pub mod cells;
mod finished;
pub mod forms;
pub mod kernel;

// The paths other crates name a module by.
pub use cells::{divided, tags, views as cell_views};
pub use forms::{binders, call, declarations, equality, join, matching};
pub use kernel::readback::{quote, shape, writes};
pub use kernel::steps::{brackets, in_attempt, owed, parts, waiting};
pub use kernel::termination::{self, holds};
pub use kernel::{entries, layer, reads, search, typed};

pub(crate) use luminus_values::{evaluate, value};

/// What of typing the layers of the rules above it run, and whoever
/// drives the rules cannot: a trait for each module, its methods written
/// once in that module. `luminus_rules` re-exports none of them.
pub mod rules_only {
    pub use crate::finished::given::GivenForRules;
    pub use crate::finished::walk::WalkForRules;
    pub use crate::forms::decided::DecidedForRules;
    pub use crate::forms::declarations::DeclarationsForRules;
    pub use crate::forms::proposition::PropositionForRules;
    pub use crate::forms::sequence::SequenceForRules;
    pub use crate::forms::verdict::VerdictForRules;
    pub use crate::kernel::entries::CheckedEntriesForRules;
    pub use crate::kernel::entries::OpenEntriesForRules;
    pub use crate::kernel::entries::ReadsBack;
    pub use crate::kernel::layer::LayerReadsForRules;
    pub use crate::kernel::layer::WholeMarkForRules;
    pub use crate::kernel::readback::shape::ShapeForRules;
    pub use crate::kernel::readback::writes::WritesForRules;
    pub use crate::kernel::scope::ScopeForRules;
    pub use crate::kernel::search::SearchForRules;
    pub use crate::kernel::steps::owed::OwedForRules;
    pub use crate::kernel::termination::holds::HoldsForRules;
    pub use crate::kernel::termination::recursion::RecursionForRules;
    pub use crate::kernel::typed::TypedForRules;
    pub use crate::kernel::typed::TypedPartsForRules;
    pub use crate::kernel::types::TypesForRules;
}
