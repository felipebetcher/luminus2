//! The source into terms: each block of a file elaborated by running the
//! rules with unknowns, and admitted by what that check kept.

mod asking;
mod report;
mod search;
mod source;
mod state;
mod tokens;
mod walk;

pub use report::printer::dump_core;
pub use source::blocks::{BlockSource, PathWritten, blocks, exported, reaches, written};
pub use source::names::{
    At, Below, Constructor, Elaborated, Export, ExternalSymbol, Failure, Found, Gives, Header,
    Module, Names, NotChecked, Place, Program, Reached, Stands,
};
pub use source::role_table::{Role, Roles, declared as roles_declared};
pub use walk::definition::{elaborate, shape_key_of};
pub use walk::root_module::MAIN;
pub use walk::starts::is_start;
