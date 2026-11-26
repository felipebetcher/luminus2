//! What the program `luminus` does, as functions: the files of a run, the
//! check of them and the report, and the command line over those.

mod arguments;
mod check;
mod command;
mod heap;
mod order;
mod parallel;
mod record;
mod sources;

pub use check::{
    Base, Elaborator, Measure, NotChecked, Report, check, check_syntax, check_with, check_within,
    dump_core,
};
pub use command::run;
pub use heap::{Heap, Stretch};
pub use parallel::{available_threads, in_order, in_parallel};
pub use record::Again;
pub use sources::{ReadError, Sources};
