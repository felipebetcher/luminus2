//! What the program `luminus` does, as functions: the files of a run, the
//! check of them and the report, and the command line over those.

// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

mod arguments;
mod check;
mod command;
mod fix;
mod order;
mod parallel;
mod sources;
mod target;

pub use check::{
    Base, NotChecked, Report, check, check_syntax, check_with, check_within, dump_core,
};
pub use command::run;
pub use fix::{Checked, Ended, Fixed, Judged, Round, fix, round};
pub use parallel::{available_threads, in_order, in_parallel};
pub use sources::{ReadError, Sources};
pub use target::Target;
