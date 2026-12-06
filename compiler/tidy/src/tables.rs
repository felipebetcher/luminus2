//! Every table the checker keeps across the steps of the walk says what
//! it is: an answer read again, with what keeps it where it holds (a
//! `Stamp` of what its reading read, `luminus_checker_state`, `kept.rs`),
//! or no answer, and what it is. The structs that hold such tables, the
//! layers of the checker, what the walk holds of the statement in work,
//! the logs and the indices of the hypotheses, opt in by a mark on each,
//! `// tidy(scope table): <why>`, and each of their fields that is a
//! `Map`, a `Set` or a `Keyed` says which by a mark on the field,
//! `// tidy(table): <keeps or no answer>`. A table added is refused until
//! it says which. The list of a `logs!` follows the names of its structs,
//! past the first `;`.
//!
//! Time: O(the bytes of the structs opted in).

use crate::marks::Ledger;
use crate::text::{self, closing};
use crate::workspace::{Group, Workspace};

pub fn check(workspace: &Workspace, ledger: &mut Ledger) {
    for (krate, file) in workspace.files() {
        if krate.group != Group::Checker {
            continue;
        }
        let code = &file.code;
        for item in &file.items {
            if !ledger.item_opted_in(file, item.line_start, "table") {
                continue;
            }
            let Some(open) = code[item.line_start..item.end]
                .find('{')
                .map(|at| item.line_start + at)
            else {
                continue;
            };
            let close = closing(code.as_bytes(), open) - 1;
            let mut body = open + 1;
            if code[item.line_start..open].contains("logs!") {
                body += code[body..close].find(';').map_or(0, |at| at + 1);
            }
            for (name, at) in tables_of(code, body, close) {
                let line = text::line_start(code, at);
                if !ledger.excused(krate, file, line, "table", "") {
                    ledger.refuse(
                        "table",
                        format!(
                            "{}:{}: `{name}`, a table of the checker with no mark \
                             `tidy(table)` that says what keeps its answers, or that it holds \
                             none",
                            file.name,
                            text::line_of(code, at)
                        ),
                    );
                }
            }
        }
    }
}

/// The fields between `from` and `to` whose type is a table (`Map`,
/// `Set`, `Keyed`), each with where its declaration begins. Field types
/// are read at depth zero of their brackets, so one written over several
/// lines is one.
fn tables_of(code: &str, from: usize, to: usize) -> Vec<(String, usize)> {
    let mut found = Vec::new();
    let mut depth = 0_i32;
    let mut start = from;
    let mut flush = |start: usize, end: usize| {
        let field = &code[start..end];
        let at = start + (field.len() - field.trim_start().len());
        let declared = field.trim();
        // Past its visibility, `pub`, `pub(crate)` or `pub(in path)`, whose
        // path holds colons of its own.
        let declared = match declared.strip_prefix("pub") {
            Some(rest) if rest.starts_with('(') => {
                rest.split_once(')').map_or(rest, |(_, declared)| declared)
            }
            Some(rest) => rest,
            None => declared,
        };
        if let Some((name, type_name)) = declared.split_once(':')
            && ["Map<", "Set<", "Keyed<"]
                .iter()
                .any(|table| type_name.contains(table))
        {
            found.push((name.trim().to_owned(), at));
        }
    };
    for (index, character) in code[from..to].char_indices() {
        match character {
            '<' | '(' | '[' | '{' => depth += 1,
            '>' | ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                flush(start, from + index);
                start = from + index + 1;
            }
            _ => {}
        }
    }
    flush(start, to);
    found
}
