//! The checker's state over one block: the `Checker` and its scope,
//! the unknowns, the logs, the frames around the walk, what an answer
//! kept, the index of what the path used, and the lookups of names, roles
//! and instances.

pub mod attributes;
pub mod checker;
pub mod context;
pub mod dependents;
pub mod kept;
pub mod layer;
pub mod logs;
pub mod operations;
pub mod path_index;
pub mod resolve;
pub mod roles;
pub mod termination;
pub mod unknowns;
