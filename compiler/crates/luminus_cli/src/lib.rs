//! What the program `luminus` does, as functions: the files of a run, the
//! check of them and the report, and the command line over those.

mod arguments;
mod check;
mod command;
mod fix;
mod order;
mod parallel;
mod records;
mod sources;
mod target;

pub use check::{
    Base, Elaborating, NotChecked, Observer, Report, check, check_observed, check_syntax,
    check_with, check_within, dump_core,
};
pub use command::run;
pub use fix::{Checked, Ended, Fixed, Judged, Round, fix, round};
pub use parallel::{available_threads, in_order, in_parallel};
pub use records::{Counts, Records, Unopened};
pub use sources::{ReadError, Sources};
pub use target::Target;
