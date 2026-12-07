//! A constructor is named by its role or by what a value says of
//! itself, never by its place.
//!
//! - A constructor's number is a type with no public field and no literal
//!   pattern (`luminus_terms`, `ConstructorNumber`), so no rule matches
//!   one against a literal or makes one from it: a rule reads it from what
//!   a declaration, a `match` or a value says, through the table of the
//!   role of its type (`luminus_values`, `enumerations.rs`), or as the one
//!   constructor of a type of one (`ConstructorNumber::ONLY`). The number
//!   itself is read (`raw`) and made (`of_raw`) only in a module that says
//!   why at its top, `//! tidy(raw_constructor_number): <why>`: where a
//!   term is defined, and the tables that number the constructors of a
//!   type of the library. A list of the constructors of a type is not
//!   indexed by a literal.
//! - No answer follows the order in which the library lists the
//!   constructors of a type the rules read by their place (`luminus_rules`,
//!   `enumerations.rs`): each table of them, an `enumeration!` or a table
//!   of `constructors!`, is checked at the role of its type, in its row of
//!   the role table (`roles!`). A table added that no role checks is
//!   refused.
//!
//! Time: O(the bytes of the sources).

use crate::marks::Ledger;
use crate::text::{self, closing, is_word};
use crate::workspace::Workspace;

pub(crate) fn check(workspace: &Workspace, ledger: &mut Ledger) {
    let mut tables = Vec::new();
    let mut checked = None;
    for (krate, file) in workspace.files() {
        let code = &file.code;
        let raw = ["of_raw(", ".raw()"]
            .into_iter()
            .filter(|pattern| code.contains(pattern))
            .collect::<Vec<_>>();
        if !raw.is_empty() && !ledger.module_excused(krate, file, "raw_constructor_number", "") {
            ledger.refuse(
                "raw_constructor_number",
                format!(
                    "{}: `{}` with no mark `//! tidy(raw_constructor_number)` at the top of \
                     the module",
                    file.name,
                    raw.join("`, `")
                ),
            );
        }
        indexed_by_a_literal(&file.name, code, ledger);
        // The tables of `enumeration!`, a name alone on its line before
        // `{`, and of `constructors!`, `Name of Field:`.
        for start in text::starts(code, "enumeration! {") {
            let rest = code[start + "enumeration! {".len()..].trim_start();
            tables.push(text::word_at(rest, 0).to_owned());
        }
        for start in text::starts(code, "constructors! {") {
            let open = start + "constructors! ".len();
            let body = &code[open..closing(code.as_bytes(), open)];
            for line in body.lines() {
                if let Some((name, field)) = line.trim().split_once(" of ")
                    && field.ends_with(':')
                    && name.chars().all(char::is_alphanumeric)
                {
                    tables.push(name.to_owned());
                }
            }
        }
        if let Some(at) = code.find("\nroles! ") {
            let open = at + code[at..].find('{').expect("the role table has a body");
            checked = Some(code[open..closing(code.as_bytes(), open)].to_owned());
        }
    }
    let checked = checked.unwrap_or_default();
    if tables.len() < 8 || checked.is_empty() {
        ledger.refuse(
            "constructor_tables",
            format!("the tables of constructors and the role table are not found: {tables:?}"),
        );
    }
    for name in tables {
        if !checked.contains(&format!("{name}::NAMES"))
            && !checked.contains(&format!("{name}::<Value>::NAMES"))
        {
            ledger.refuse(
                "constructor_tables",
                format!("`{name}`, a table of constructors read by place that no role checks"),
            );
        }
    }
}

/// A list of the constructors of a type indexed by a literal, the number
/// past the type: `.get(1)`, `[0]`, `.first()`.
fn indexed_by_a_literal(name: &str, code: &str, ledger: &mut Ledger) {
    let bytes = code.as_bytes();
    for (at, _) in code.match_indices(['.', '[']) {
        let rest = &code[at..];
        let literal = |inside: &str, close: char| {
            inside.find(close).is_some_and(|end| {
                let argument = inside[..end].trim();
                !argument.is_empty() && argument.bytes().all(|byte| byte.is_ascii_digit())
            })
        };
        let indexed = rest.starts_with(".first()")
            || rest.starts_with(".last()")
            || rest
                .strip_prefix(".get(")
                .is_some_and(|inside| literal(inside, ')'))
            || rest
                .strip_prefix(".nth(")
                .is_some_and(|inside| literal(inside, ')'))
            || (rest.starts_with('[')
                && at > 0
                && (is_word(bytes[at - 1]) || matches!(bytes[at - 1], b')' | b'?'))
                && literal(&rest[1..], ']'));
        if !indexed {
            continue;
        }
        // The receiver: the expression back to where its statement begins,
        // with no field read inside it.
        let begins = code[..at]
            .rfind([';', '{', '}', '|', ','])
            .map_or(0, |found| found + 1);
        let receiver = &code[begins..at];
        if receiver.contains("constructor") && !receiver.contains("field") {
            ledger.refuse(
                "raw_constructor_number",
                format!(
                    "{name}:{}: a constructor named by a bare number, past the table of its \
                     type: {}",
                    text::line_of(code, at),
                    receiver.trim()
                ),
            );
        }
    }
}
