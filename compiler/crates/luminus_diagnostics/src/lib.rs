//! Errors as data.
//!
//! tidy(costless): the modules of the crate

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
