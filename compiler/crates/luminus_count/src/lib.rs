//! The count of uses: the log of events the rules write, its one replay and
//! the analyses the replay calls (uses, what is closed, what runs, the atomic
//! region, captures, copies compiled), looks, and the view of the log that
//! writes nothing.
//!
//! The third layer of the rules (`compiler/architecture.md`, Who runs
//! the rules): what it keeps is a part of the check, its operations are
//! methods of its view (`layer.rs`, `Counting`), and it knows nothing of
//! typing, of a `Typed` or of a statement.
//!
//! tidy(costless): the modules of the crate
//! tidy(scope ends): the count, whose every walk ends

pub mod action;
mod constant;
mod entries;
pub mod faults;
mod frames;
pub mod here;
pub mod layer;
pub mod log;
pub(crate) mod logged;
mod looks;
mod matching;
pub(crate) mod memos;
pub mod paths;
pub mod records;
pub mod replay;

pub use constant::CountReads;
pub(crate) use luminus_values::{evaluate, value};

/// What of the count the layers of the rules above it run, and whoever
/// drives the rules cannot: a trait for each module, its methods written
/// once in that module. `luminus_rules` re-exports none of them.
pub mod rules_only {
    pub use crate::action::ActionForRules;
    pub use crate::constant::ConstantForRules;
    pub use crate::entries::EntriesForRules;
    pub use crate::frames::FramesForRules;
    pub use crate::layer::HoldsCountKept;
    pub use crate::log::BeganForRules;
    pub use crate::log::LogForRules;
    pub use crate::log::LogReadsForRules;
    pub use crate::log::SubjectForRules;
    pub use crate::log::WalkGaveForRules;
    pub use crate::looks::LooksForRules;
    pub use crate::replay::ReplayForRules;
    pub use crate::replay::compiled::CompiledForRules;
}
