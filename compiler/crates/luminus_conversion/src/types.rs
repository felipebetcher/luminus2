//! Types as conversion reads them: the telescope of a function type or a
//! record, the constructors of a `type`, the walk of a type and the
//! properties read through it (what can be built, the class, the kind,
//! the judgments), whether a value mentions something, the reading of a
//! goal's head, what an `Equal` stands for, the names the rules know, and
//! the type of a call.
//!
//! Cost: none here; each module states the cost of its reading.

pub mod built;
pub mod calls;
pub mod class;
pub mod constructors;
pub mod equality;
pub mod goals;
pub mod judgment;
pub mod kinds;
pub mod known;
pub mod mentions;
pub mod telescope;
pub mod type_of_waiting;
pub mod walk;
