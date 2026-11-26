//! What a run records of itself for a person, beside what it answers: the
//! lines of a measure (`LUMINUS_MEASURE`) and of a trace
//! (`LUMINUS_TRACE`), appended to the file a variable of the environment
//! names, read once when the process first asks.
//!
//! A record is a line, or the lines of one run, written in one call to a
//! file opened to append: runs on several threads write whole lines, and
//! the lines of one run stay together. Nothing is read back, so a record
//! changes no answer.
//!
//! Time: with no file named, one read of a variable for the process; with
//! one, a file opened and written for each record.

use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// The variable that names the file of the measure.
pub const MEASURE: &str = "LUMINUS_MEASURE";

/// The file the variable `MEASURE` names, read once.
#[must_use]
pub fn measure_file() -> Option<&'static Path> {
    static FILE: OnceLock<Option<PathBuf>> = OnceLock::new();
    FILE.get_or_init(|| std::env::var_os(MEASURE).map(PathBuf::from))
        .as_deref()
}

/// `text` appended to the file `path`, in one write. A file that cannot
/// be opened or written loses the record and nothing else.
pub fn append(path: &Path, text: &str) {
    use std::io::Write as _;
    if let Ok(mut file) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
    {
        let _ = file.write_all(text.as_bytes());
    }
}

/// `line` appended to the file of the measure, where one is named.
pub fn measured(line: &str) {
    if let Some(path) = measure_file() {
        append(path, line);
    }
}
