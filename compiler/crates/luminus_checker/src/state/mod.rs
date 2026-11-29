//! The checker's state over one block: the `Checker` and its scope,
//! the unknowns, the logs, the frames around the walk, what an answer
//! kept, the index of what the path used, and the lookups of names, roles
//! and instances. A module here calls only modules of its folder and of
//! the folders below it (`compiler/architecture.md`, The checker).

pub(crate) mod attributes;
pub(crate) mod checker;
pub(crate) mod context;
pub(crate) mod dependents;
pub(crate) mod kept;
pub(crate) mod layer;
pub(crate) mod logs;
pub(crate) mod operations;
pub(crate) mod path_index;
pub(crate) mod resolve;
pub(crate) mod roles;
pub(crate) mod termination;
pub(crate) mod unknowns;
