//! What waits: the requests that wait for what they read to be solved,
//! and the stages that fill what a statement left open at its end.
//!
//! tidy(costless): the modules of what waits

pub(crate) mod boundary;
pub mod stages;
pub mod waiting;
