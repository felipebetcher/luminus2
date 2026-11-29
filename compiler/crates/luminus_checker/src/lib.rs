//! The source into terms: each block of a file elaborated by running the
//! rules with unknowns, and admitted by what that check kept.

mod asking;
mod report;
mod search;
mod state;
mod tokens;
mod walk;

pub use report::printer::dump_core;
pub use walk::definition::{elaborate, shape_key_of};
pub use walk::root_module::MAIN;
pub use walk::starts::is_start;
