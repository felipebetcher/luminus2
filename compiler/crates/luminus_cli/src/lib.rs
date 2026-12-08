//! What the program `luminus` does, as functions: the files of a run, the
//! check of them and the report, and the command line over those.
//!
//! tidy(costless): the modules of the crate

mod arguments;
mod build;
mod check;
mod clang;
mod command;
mod dump_copies;
mod fix;
mod order;
mod parallel;
mod sources;
mod target;
mod walk_of_build;

pub use build::{NotBuilt, executable};
pub use check::{Base, Frozen, NotChecked, Report, check, check_syntax, check_with};
pub use clang::{ClangFailed, Linked, Output, clang};
pub use command::run;
pub(crate) use fix::Ended;
pub(crate) use fix::fix;
pub use fix::{Checked, Judged, Round, round};
pub use parallel::{available_threads, in_parallel};
pub use sources::{ReadError, Sources};
