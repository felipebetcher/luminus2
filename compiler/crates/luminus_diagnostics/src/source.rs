//! What a writer of diagnostics reads of the files of a run.
//!
//! tidy(costless): a trait: what a writer reads of the files

use luminus_structures::{LineColumn, Lines};

use crate::File;

/// One file: the path it was named by, its text and its lines.
#[derive(Clone, Copy)]
pub struct Source<'run> {
    pub path: &'run str,
    pub text: &'run str,
    pub lines: &'run Lines,
}

impl Source<'_> {
    /// The line and the column of an offset, which may be the end of the
    /// text. O(log lines).
    #[must_use]
    pub fn line_column(&self, offset: u32) -> LineColumn {
        self.lines.line_column(offset)
    }

    /// The text of the line that holds `offset`, without the end of the
    /// line. O(the length of the line).
    #[must_use]
    pub(crate) fn line(&self, offset: u32) -> &str {
        let offset = (offset as usize).min(self.text.len());
        let column = self.line_column(offset as u32).column as usize;
        let start = offset + 1 - column;
        let bytes = &self.text.as_bytes()[start..];
        let length = luminus_structures::find_byte(b'\n', bytes).unwrap_or(bytes.len());
        let line = self.text.get(start..start + length).unwrap_or_default();
        line.strip_suffix('\r').unwrap_or(line)
    }
}

/// The files of a run, by their numbers.
pub trait Sources {
    /// The file of a number this run gave.
    fn source(&self, file: File) -> Source<'_>;
}
