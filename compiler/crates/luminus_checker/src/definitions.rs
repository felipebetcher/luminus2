//! The definitions of a block: a block of a file checked into a frozen
//! block (`block.rs`); its statements (`statement.rs`); a definition, its
//! declared type and its body (`definition.rs`); a `type` (`types.rs`); a
//! declaration that plays a role (`roles.rs`), checked against the role's
//! expected type (`expected_types.rs`); the root module of a build and
//! its `main` (`root_module.rs`); the logs a former declares
//! (`logs_declared.rs`); a member a block binds by name, written over the
//! locals it mentions (`local.rs`); and a function given whole as a
//! field, written as a member of its own (`lifted.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod block;
pub(crate) mod build;
pub(crate) mod definition;
pub(crate) mod expected_types;
pub(crate) mod lifted;
pub(crate) mod local;
mod logs_declared;
pub(crate) mod roles;
pub(crate) mod root_module;
pub(crate) mod statement;
pub(crate) mod types;
