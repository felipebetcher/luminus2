//! Types as conversion reads them: the telescope of a function type or a
//! record, the constructors of a `type`, the walk of a type and the
//! properties read through it (what can be built, the class, the kind,
//! the judgments, another former), whether a value mentions something, the reading of a
//! goal's head, what an `Equal` stands for, the names the rules know, and
//! the type of a call.
//!
//! Cost: none here; each module states the cost of its reading.

mod another_former;
pub mod built;
mod calls;
pub mod class;
pub mod constructors;
pub(crate) mod equality;
pub mod goals;
pub mod holds;
pub mod judgment;
mod kinds;
pub mod known;
pub mod mentions;
pub mod telescope;
mod type_of_waiting;
pub mod walk;

// What the rules above run of these modules (`crate::rules_only`).
pub use built::BuiltForRules;
pub use calls::CallsForRules;
pub use class::ClassForRules;
pub use constructors::ConstructorsForRules;
pub use equality::EqualityForRules;
pub use judgment::JudgmentForRules;
pub use kinds::KindsForRules;
pub use known::KnownForRules;
pub use mentions::MentionsForRules;
pub use telescope::TelescopeForRules;
pub use type_of_waiting::TypeOfWaitingForRules;
pub use walk::WalkForRules;
