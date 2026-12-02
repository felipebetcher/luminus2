//! Errors as data.

// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

mod code;
mod diagnostic;
mod fix;
mod json;
mod source;
mod text;

pub use code::{Code, NoSuchCode, Severity};
pub use diagnostic::{Diagnostic, Edit, File, Location, Message, Note, SourceFile, Value};
pub use fix::FixRound;
pub use json::{write_json, write_json_string};
pub use source::{Source, Sources};
pub use text::write_text;
