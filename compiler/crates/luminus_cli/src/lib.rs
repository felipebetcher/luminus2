//! What the program `luminus` does, as functions: the files of a run, the
//! check of them and the report, and the command line over those.

mod arguments;
mod check;
mod command;
mod order;
mod parallel;
mod sources;

pub use check::{NotChecked, Report, check, check_syntax};
pub use command::run;
pub use parallel::{available_threads, in_parallel, in_parallel_with_stack};
pub use sources::{ReadError, Sources};
