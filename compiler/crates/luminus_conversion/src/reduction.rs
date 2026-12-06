//! Reduction: weak head, a value opened to its head as conversion opens
//! it, and the steps a rule that compares takes on a neutral that
//! evaluation leaves waiting (`spine.rs`, `compared_step`): a cast, a
//! case on a proof, a rule of computation, a declared function computed
//! by the equation of its result, a call the checker runs, a step of an
//! address, a float literal read.
//!
//! Cost: none here; each module states the cost of its step.

pub mod addresses;
pub mod case_on_proof;
pub mod cast;
pub mod checked;
pub mod equation;
pub mod floats;
pub mod held;
pub mod operands;
pub mod rules_of_computation;
pub mod spine;
pub mod weak_head;
