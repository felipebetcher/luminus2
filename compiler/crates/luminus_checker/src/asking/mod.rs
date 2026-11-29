//! The readers and askers of the rules: unification and the questions
//! that go on from what conversion left blocked, the readers of a value
//! by its shape and where a step stands, addresses, views, the table of
//! instances, a member of the library by its role, the drivers of binders
//! and of a function, and what a request for a token reads. A module here
//! calls only modules of its folder and of the folders below it
//! (`compiler/architecture.md`, The checker).

pub(crate) mod actions;
pub(crate) mod addresses;
pub(crate) mod crossing;
pub(crate) mod function_drivers;
pub(crate) mod heads;
pub(crate) mod instances;
pub(crate) mod layer;
pub(crate) mod library;
pub(crate) mod log_entries;
pub(crate) mod operands;
pub(crate) mod parts;
pub(crate) mod shapes;
pub(crate) mod token_requests;
pub(crate) mod unify;
pub(crate) mod views;
pub(crate) mod woken;
