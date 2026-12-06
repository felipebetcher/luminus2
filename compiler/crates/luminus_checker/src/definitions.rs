//! The definitions of a block: the statements of a block into the members
//! of a frozen block (`definition.rs`); a declaration that plays a role
//! checked against the role's expected type (`expected_types.rs`); the
//! root module of a build and its `main` (`root_module.rs`); the logs a
//! former declares (`logs_declared.rs`); and a member a block binds by
//! name, written over the locals it mentions (`local.rs`), and a function
//! given whole as a field, written as a member of its own (`lifted.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod definition;
pub(crate) mod expected_types;
pub(crate) mod lifted;
pub(crate) mod local;
pub(crate) mod logs_declared;
pub(crate) mod root_module;
