//! What a block is read from: the statements of a file grouped into
//! blocks and the paths a file writes from a root (`blocks`), the names
//! of a file, the module a file is once checked and the modules of a run
//! (`names`), what a block asks of what is outside it (`outside`), what
//! the prefixes at the head of a node say (`marks`), the roles the
//! compiler reads with the run's table of their declarations
//! (`role_table`), and the operations of numbers (`operations`).

// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

pub mod blocks;
pub mod marks;
pub mod names;
pub mod operations;
pub mod outside;
pub mod role_table;

pub use blocks::{BlockSource, PathWritten, blocks, exported, reaches, written};
pub use names::{
    At, Below, CheckedBlock, Constructor, Export, ExternalSymbol, Failure, Found, Gives, Header,
    Module, Names, NotChecked, NumberOperation, Place, Program, Reached, Stands,
};
pub use role_table::{Role, Roles, declared as roles_declared};
