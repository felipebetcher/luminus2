//! The source into terms: each block of a file checked_block by running the
//! rules with unknowns, and admitted by what that check kept.

mod asking;
mod report;
mod search;
mod state;
mod tokens;
mod walk;

pub use report::printer::dump_core;
pub use walk::definition::{check_block, shape_key_of};
pub use walk::root_module::MAIN;
pub use walk::starts::is_start;
