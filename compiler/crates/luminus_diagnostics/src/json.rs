//! A diagnostic as a program reads it: one JSON object on one line, with
//! the fields of `language/errors.md` in their order.
//!
//! It is written by hand, so reporting an error needs no library. Writing
//! one diagnostic is O(what is written), and O(log lines) for each place.

use std::fmt::Write;

use crate::{Diagnostic, Location, Sources, Value};

const WRITES: &str = "a string takes any text";

/// Writes a diagnostic as one object, with no line break after it.
pub fn write_json(diagnostic: &Diagnostic<Location>, sources: &impl Sources, out: &mut String) {
    let code = diagnostic.code;
    write!(
        out,
        "{{\"code\": \"{code}\", \"severity\": \"{}\", \"error\": ",
        code.severity().word()
    )
    .expect(WRITES);
    write_json_string(code.title(), out);
    out.push_str(", \"rules\": [");
    for (index, rule) in diagnostic.rules().iter().enumerate() {
        separate(index, out);
        write_json_string(rule, out);
    }
    out.push_str("], ");
    place(diagnostic.place, sources, out);
    out.push_str(", \"message\": ");
    let mut message = String::new();
    diagnostic.message.write(&mut message);
    write_json_string(&message, out);
    out.push_str(", \"data\": {");
    for (index, (name, value)) in diagnostic.message.data().iter().enumerate() {
        separate(index, out);
        write_json_string(name, out);
        out.push_str(": ");
        value_json(value, out);
    }
    out.push_str("}, \"notes\": [");
    for (index, note) in diagnostic.notes.iter().enumerate() {
        separate(index, out);
        out.push('{');
        place(note.place, sources, out);
        out.push_str(", \"message\": ");
        message.clear();
        note.message.write(&mut message);
        write_json_string(&message, out);
        out.push('}');
    }
    out.push_str("], \"edits\": [");
    for (index, edit) in diagnostic.edits.iter().enumerate() {
        separate(index, out);
        out.push('{');
        place(edit.place, sources, out);
        out.push_str(", \"replacement\": ");
        write_json_string(&edit.replacement, out);
        out.push('}');
    }
    out.push_str("]}");
}

fn separate(index: usize, out: &mut String) {
    if index > 0 {
        out.push_str(", ");
    }
}

/// `"file": ..., "start": {...}, "end": {...}`.
fn place(place: Location, sources: &impl Sources, out: &mut String) {
    let source = sources.source(place.file);
    out.push_str("\"file\": ");
    write_json_string(source.path, out);
    for (name, offset) in [("start", place.start), ("end", place.end)] {
        let at = source.line_column(offset);
        write!(
            out,
            ", \"{name}\": {{\"line\": {}, \"column\": {}, \"offset\": {offset}}}",
            at.line, at.column
        )
        .expect(WRITES);
    }
}

// tidy(bounded): two levels: a value of a message is a list of texts at most
fn value_json(value: &Value, out: &mut String) {
    match value {
        Value::Text(text) => write_json_string(text, out),
        Value::Count(count) => write!(out, "{count}").expect(WRITES),
        Value::List(values) => {
            out.push('[');
            for (index, value) in values.iter().enumerate() {
                separate(index, out);
                value_json(value, out);
            }
            out.push(']');
        }
        Value::Record(fields) => {
            out.push('{');
            for (index, (name, value)) in fields.iter().enumerate() {
                separate(index, out);
                write_json_string(name, out);
                out.push_str(": ");
                value_json(value, out);
            }
            out.push('}');
        }
    }
}

/// Writes a text as a JSON string: `"`, `\` and the control characters
/// escaped, every other character as it is.
pub fn write_json_string(text: &str, out: &mut String) {
    out.push('"');
    for character in text.chars() {
        match character {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            control if control < ' ' => {
                write!(out, "\\u{:04x}", control as u32).expect(WRITES);
            }
            other => out.push(other),
        }
    }
    out.push('"');
}
