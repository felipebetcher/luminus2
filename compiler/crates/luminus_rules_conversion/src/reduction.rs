//! Reduction: weak head, a value opened to its head as conversion opens
//! it, and the steps a rule that compares takes on a neutral that
//! evaluation leaves waiting (`spine.rs`, `compared_step`): a cast, a
//! case on a proof, a rule of computation, a declared function computed
//! by the equation of its result, a call the checker runs, a step of an
//! address, a float literal read.
//!
//! Cost: none here; each module states the cost of its step.

pub mod addresses;
mod case_on_proof;
mod cast;
pub mod checked;
mod equation;
mod floats;
mod held;
mod known;
mod lanes;
mod operands;
pub mod rules_of_computation;
mod spine;
pub mod weak_head;

// What the rules above run of these modules (`crate::rules_only`).
pub use addresses::AddressesForRules;
pub use cast::CastForRules;
pub use checked::CheckedForRules;
pub use equation::{EquationForRules, Externals};
pub use floats::FloatsForRules;
pub use held::HeldForRules;
pub use rules_of_computation::RulesOfComputationForRules;
