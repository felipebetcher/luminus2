//! A diagnostic as a person, or a model that reads a terminal, sees it.
//!
//! ```text
//! error[LUS0001]: syntax error: a list of one entry is not a value: write `{ e }`
//!  --> examples/sum.lus:3:5
//!   |
//! 3 | x = (a + b);
//!   |     ^^^^^^^
//!   = rule: syntax.md#grammar
//!   = fix: examples/sum.lus:3:5: replace `(` with `{ `
//!   = fix: examples/sum.lus:3:11: replace `)` with ` }`
//! ```
//!
//! The line is quoted and a fix shows the text it takes away, so the reader
//! has the exact bytes to change without reading the file again: asked to
//! restate the lines it edits, a model fixes far more errors (Deligiannis
//! et al., "Fixing Rust Compilation Errors using LLMs", 2023). The rule is
//! the section of `language/` to read.
//!
//! Writing one diagnostic is O(what is written), and O(log lines) for each
//! place.

use std::fmt::Write;

use crate::{Diagnostic, Location, Sources};

/// Writes a diagnostic, ending with a line break and with no colour.
pub fn write_text(diagnostic: &Diagnostic<Location>, sources: &impl Sources, out: &mut String) {
    let code = diagnostic.code;
    write!(out, "{}[{code}]: {}", code.severity().word(), code.title()).expect(WRITES);
    if !diagnostic.message.is_empty() {
        out.push_str(": ");
        diagnostic.message.write(out);
    }
    out.push('\n');

    let place = diagnostic.place;
    let source = sources.source(place.file);
    let start = source.line_column(place.start);
    // The gutter is as wide as the number of the line.
    let width = start.line.ilog10() as usize + 1;
    let gutter = " ".repeat(width + 1);
    arrow(out, sources, place, width);
    writeln!(out, "{gutter}|").expect(WRITES);
    let line = source.line(place.start);
    writeln!(out, "{} | {line}", start.line).expect(WRITES);
    write!(out, "{gutter}| ").expect(WRITES);
    // A tab of the line is kept so that the carets stand under the place.
    // A place that goes past the line stops at its end, and one that
    // covers nothing has one caret.
    let begin = start.column as usize - 1;
    let end = begin + (place.end.saturating_sub(place.start)) as usize;
    let mut carets = 0;
    for (at, character) in line.char_indices() {
        if at < begin {
            out.push(if character == '\t' { '\t' } else { ' ' });
        } else if at < end {
            carets += 1;
        }
    }
    out.push_str(&" ".repeat(begin.saturating_sub(line.len())));
    out.push_str(&"^".repeat(carets.max(1)));
    out.push('\n');

    if !diagnostic.rules().is_empty() {
        writeln!(out, "{gutter}= rule: {}", diagnostic.rules().join(", ")).expect(WRITES);
    }
    for edit in &diagnostic.edits {
        let source = sources.source(edit.place.file);
        let at = source.line_column(edit.place.start);
        let old = source
            .text
            .get(edit.place.start as usize..edit.place.end as usize)
            .unwrap_or_default();
        write!(
            out,
            "{gutter}= fix: {}:{}:{}: ",
            source.path, at.line, at.column
        )
        .expect(WRITES);
        // A line break is written `\n`, so a fix stays on one line.
        let old = old.replace('\n', "\\n");
        let new = edit.replacement.replace('\n', "\\n");
        match (old.is_empty(), new.is_empty()) {
            (true, _) => writeln!(out, "insert `{new}`"),
            (false, true) => writeln!(out, "delete `{old}`"),
            (false, false) => writeln!(out, "replace `{old}` with `{new}`"),
        }
        .expect(WRITES);
    }
    for note in &diagnostic.notes {
        out.push_str("note: ");
        note.message.write(out);
        out.push('\n');
        arrow(out, sources, note.place, width);
    }
}

const WRITES: &str = "a string takes any text";

/// ` --> path:line:column`, the arrow under the gutter.
fn arrow(out: &mut String, sources: &impl Sources, place: Location, width: usize) {
    let source = sources.source(place.file);
    let at = source.line_column(place.start);
    let pad = " ".repeat(width);
    writeln!(out, "{pad}--> {}:{}:{}", source.path, at.line, at.column).expect(WRITES);
}
