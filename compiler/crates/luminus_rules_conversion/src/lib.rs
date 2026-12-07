//! Weak head, conversion and what it leaves blocked, the rules of computation
//! in force, the steps a comparison opens (equations, casts, rows of `Equal`,
//! floats), the reading of numbers, and what conversion asks of a type (the
//! walk, the class, what can be built, the judgments, levels). It is one
//! knot: each of these calls weak head or conversion back. `layout` and
//! `rep` it opens and does not define: `luminus_rules_layout` computes them,
//! through the two functions the check is made with (`Externals`).
//!
//! The second layer of the rules (`compiler/architecture.md`, Who runs
//! the rules): it holds the layer of work beneath (`layer.rs`,
//! `Converting`), and knows nothing of the count, of typing or of a
//! statement.
//!
//! tidy(costless): the modules of the crate
//!
//! tidy(scope ends): the rules, whose every walk ends

pub mod arithmetic;
pub mod comparison;
pub mod kept;
pub mod layer;
mod memos;
mod reduction;
mod sites;
mod types;

/// What of conversion the layers of the rules above it run, and whoever
/// drives the rules cannot: a trait for each module, its methods written
/// once in that module. `luminus_rules` re-exports none of them.
pub mod rules_only {
    pub use crate::arithmetic::NumberLayersForRules;
    pub use crate::arithmetic::PolynomialsForRules;
    pub use crate::arithmetic::PropositionsForRules;
    pub use crate::arithmetic::StatedLawsForRules;
    pub use crate::comparison::LevelForRules;
    pub use crate::comparison::OpenedForRules;
    pub use crate::comparison::QuestionsForRules;
    pub use crate::comparison::ReadingsForRules;
    pub use crate::comparison::UndecidedForRules;
    pub use crate::comparison::ValuesOfForRules;
    pub use crate::layer::RefiningForRules;
    pub use crate::layer::WorkForRules;
    pub use crate::memos::MemosForRules;
    pub use crate::reduction::AddressesForRules;
    pub use crate::reduction::CastForRules;
    pub use crate::reduction::CheckedForRules;
    pub use crate::reduction::EquationForRules;
    pub use crate::reduction::FloatsForRules;
    pub use crate::reduction::HeldForRules;
    pub use crate::reduction::RulesOfComputationForRules;
    pub use crate::sites::SitesForRules;
    pub use crate::types::BuiltForRules;
    pub use crate::types::CallsForRules;
    pub use crate::types::ClassForRules;
    pub use crate::types::ConstructorsForRules;
    pub use crate::types::EqualityForRules;
    pub use crate::types::JudgmentForRules;
    pub use crate::types::KindsForRules;
    pub use crate::types::KnownForRules;
    pub use crate::types::MentionsForRules;
    pub use crate::types::TelescopeForRules;
    pub use crate::types::TypeOfWaitingForRules;
    pub use crate::types::WalkForRules;
}

// The externals conversion opens and does not define, which whoever
// makes a check sets.
pub use reduction::Externals;

// The paths other crates name a module by.
pub use arithmetic::numbers;
pub use comparison::{level, undecided, unify, values_of};
pub use reduction::rules_of_computation as computation;
pub use reduction::{addresses, checked, weak_head};
pub use types::{
    built, class, constructors, goals, holds, judgment, known, mentions, telescope, walk,
};

pub(crate) use luminus_values::{answers, enumerations, evaluate, reads, value};
