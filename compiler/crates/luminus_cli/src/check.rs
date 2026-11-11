//! The check of the files of a run, and what it reports.
//!
//! Today a check reports the syntax errors of every file. The stages to
//! come enter here: the graph of the modules, the elaboration of each
//! block, the kernel on its thread and what the cache keeps. Each gives
//! its diagnostics to the same report, and what builds a program takes a
//! report with no error.

use luminus_diagnostics::{Diagnostic, Location, Severity};

use crate::Sources;

/// What a check found, in the order a run reports it: the files in the
/// order of their numbers, and inside a file by position
/// (`language/errors.md`, What a run reports).
pub struct Report {
    diagnostics: Vec<Diagnostic<Location>>,
}

impl Report {
    /// The errors and the warnings, in the order they are reported.
    #[must_use]
    pub fn diagnostics(&self) -> &[Diagnostic<Location>] {
        &self.diagnostics
    }

    /// Whether the run fails: it has an error, or a warning that counts as
    /// one.
    #[must_use]
    pub fn fails(&self, deny_warnings: bool) -> bool {
        self.diagnostics
            .iter()
            .any(|diagnostic| deny_warnings || diagnostic.code.severity() == Severity::Error)
    }
}

/// Checks the files. O(the syntax errors, and the sort of them).
#[must_use]
pub fn check(sources: &Sources) -> Report {
    let mut diagnostics = Vec::new();
    for file in sources.files() {
        for error in sources.tree(file).errors() {
            diagnostics.push(error.diagnostic().map_places(|bytes| Location {
                file,
                start: bytes.start,
                end: bytes.end,
            }));
        }
    }
    diagnostics.sort_by_key(|diagnostic| {
        let place = diagnostic.place;
        (place.file, place.start, place.end, diagnostic.code)
    });
    Report { diagnostics }
}
