//! The source into terms: each block of a file elaborated by running the
//! kernel's rules with unknowns, and frozen for the kernel to admit.

mod actions;
mod blocks;
mod call;
mod definition;
mod elaboration;
mod expression;
mod front;
mod names;
mod quote;
mod rows;
mod some;
mod termination;
mod unify;
mod usage;
mod walk;

pub use blocks::{BlockSource, blocks};
pub use definition::elaborate;
pub use names::{At, Constructor, Elaborated, Export, Names, NotChecked, Place, ReadOf};
