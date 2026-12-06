//! What a block is read from: the attributes of the language by name
//! (`attribute_names`), the statements of a file grouped into
//! blocks and the paths a file writes from a root (`blocks`), the names
//! of a file, the module a file is once checked and the modules of a run
//! (`names`), what a block asks of what is outside it (`outside`), what
//! the prefixes at the head of a node say (`marks`), the roles the
//! compiler reads with the run's table of their declarations
//! (`role_table`), and the operations of numbers (`operations`).
//!
//! tidy(costless): the modules of the crate and what it exports

// The lints of every crate of the checker (`clippy.toml`): nothing here
// takes the checker's state, so an error read here holds no wait, and is
// still dropped only where it says why.
#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]

pub mod attribute_names;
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
