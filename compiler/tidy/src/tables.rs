//! Every table of the rules and of the checker says what it is: an answer
//! read again, with what keeps it right while the state it read changes
//! (a `Stamp` of what its reading read, `luminus_checker_state`,
//! `kept.rs`; a mark taken back with the attempt; a key that holds all it
//! read), or no answer, and what it holds. A memo whose answer goes stale
//! accepts a wrong program, and nothing else in the code says which
//! tables can.
//!
//! The scope is every crate of those two groups, with no opt-in: each
//! field of a `struct`, a `union` or a variant of an `enum` whose type
//! names a table, and each field a macro called outside a function
//! declares (`logs!`: past its header, the first `;`), says which by a
//! mark on the field, `// tidy(table): <keeps or no answer>`. A table
//! added is refused until it says which. A struct that lives only inside
//! one call is in the scope too: the steps of one walk can change what an
//! answer read, as a premise taken to hold does.
//!
//! A table that keeps its answers by its type needs no mark: an
//! `Answers` (`luminus_values`, `answers.rs`) keeps an answer only with
//! what its reading read, and drops it where that changes, so its type
//! says what a mark would. It is no type of `TABLES`.
//!
//! A table is a type of `TABLES`, or a `type` declared as one where the
//! field can name it: its file, its crate (`pub(crate)`, `pub(super)`)
//! or everywhere (`pub`). The scan does not see a table held in a local
//! `let`, whose whole life one body shows, nor one behind a type of no
//! such name (a `Vec` read by an id).
//!
//! Time: O(the bytes of the sources) to find the aliases of tables, then
//! one pass over them for each alias found; O(the bytes of the crates in
//! the scope) for their fields.

use crate::marks::Ledger;
use crate::text::{self, closing, is_word, item_keyword};
use crate::workspace::{Group, Workspace};
use std::collections::BTreeSet;

/// The groups whose tables keep answers across the steps of a walk.
const SCOPE: [Group; 2] = [Group::Rules, Group::Checker];

/// The types that are tables: the maps, the sets, the rows and the memos
/// of the base, and the maps and sets of the standard library. A type of
/// the base that keeps answers by a key is added here, but one that
/// keeps them right by its type (`Answers`); one that holds a map to be
/// a value (a polynomial, a block) is no table.
const TABLES: &[&str] = &[
    "Map",
    "Set",
    "TrailedMap",
    "PersistentMap",
    "Memo",
    "InternTable",
    "Table",
    "TrailedRows",
    "SettledMap",
    "Shapes",
    "HashMap",
    "HashSet",
    "BTreeMap",
    "BTreeSet",
];

pub(crate) fn check(workspace: &Workspace, ledger: &mut Ledger) {
    let aliases = table_aliases(workspace);
    for (krate, file) in workspace.files() {
        if !SCOPE.contains(&krate.group) {
            continue;
        }
        let tables = seen_tables(&aliases, &krate.name, &file.name);
        let code = &file.code;
        let bytes = code.as_bytes();
        let functions = text::functions(code);
        for item in &file.items {
            let line_end = code[item.line_start..]
                .find('\n')
                .map_or(code.len(), |end| item.line_start + end);
            let Some((keyword, at)) = item_keyword(&code[item.line_start..line_end]) else {
                continue;
            };
            let start = item.line_start + at;
            let mut fields = Vec::new();
            match keyword {
                "struct" | "union" => {
                    if let Some(open) = body_open(code, start, item.end) {
                        let close = closing(bytes, open) - 1;
                        fields_of(code, open + 1, close, &tables, true, &mut fields);
                    }
                }
                "enum" => {
                    if let Some(open) = body_open(code, start, item.end) {
                        let close = closing(bytes, open) - 1;
                        variants_of(code, open + 1, close, &tables, &mut fields);
                    }
                }
                "macro" => {
                    let inside = functions
                        .iter()
                        .any(|function| function.open < start && start < function.close);
                    let open = code[start..item.end]
                        .find(['{', '(', '['])
                        .map(|at| start + at);
                    if let Some(open) = open.filter(|_| !inside) {
                        let close = closing(bytes, open) - 1;
                        let header = header_end(code, open + 1, close);
                        fields_of(code, header, close, &tables, false, &mut fields);
                    }
                }
                _ => {}
            }
            for (name, at) in fields {
                let line = text::line_start(code, at);
                if !ledger.excused(krate, file, line, "table", "") {
                    ledger.refuse(
                        "table",
                        format!(
                            "{}:{}: `{name}`, a table of the {} group with no mark `tidy(table)` \
                             that says what keeps its answers right, or that it holds none",
                            file.name,
                            text::line_of(code, at),
                            krate.group.word()
                        ),
                    );
                }
            }
        }
    }
}

/// Where a `type` can be named: in its file, its crate or anywhere.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reach {
    File,
    Crate,
    Everywhere,
}

/// A `type` of the workspace that names a table: its name, where it
/// stands and where it can be named.
struct Alias {
    name: String,
    krate: String,
    file: String,
    reach: Reach,
}

impl Alias {
    fn seen_from(&self, krate: &str, file: &str) -> bool {
        match self.reach {
            Reach::File => self.file == file,
            Reach::Crate => self.krate == krate,
            Reach::Everywhere => true,
        }
    }
}

/// Each `type` of the workspace, outside an `impl`, whose definition
/// names a table, to a fixed point: each definition is read with the
/// tables its own file sees.
fn table_aliases(workspace: &Workspace) -> Vec<Alias> {
    let mut written = Vec::new();
    for (krate, file) in workspace.files() {
        let code = &file.code;
        let impls = text::impl_types(code);
        for item in &file.items {
            let line = &code[item.line_start..item.end];
            let Some(("type", at)) = item_keyword(line) else {
                continue;
            };
            if impls
                .iter()
                .any(|(open, close, _)| *open < item.line_start && item.line_start < *close)
            {
                continue;
            }
            let start = item.line_start + at + "type".len();
            let name = text::word_at(code, first(code, start, item.end));
            let Some((_, definition)) = code[start..item.end].split_once('=') else {
                continue;
            };
            let visibility = line.trim_start();
            let reach = if visibility.starts_with("pub(") {
                Reach::Crate
            } else if visibility.starts_with("pub ") {
                Reach::Everywhere
            } else {
                Reach::File
            };
            let alias = Alias {
                name: name.to_owned(),
                krate: krate.name.clone(),
                file: file.name.clone(),
                reach,
            };
            written.push((alias, definition.to_owned()));
        }
    }
    let mut tables: Vec<Alias> = Vec::new();
    loop {
        let mut found = Vec::new();
        for (index, (alias, definition)) in written.iter().enumerate() {
            let seen = seen_tables(&tables, &alias.krate, &alias.file);
            if names_table(definition, &seen) {
                found.push(index);
            }
        }
        if found.is_empty() {
            return tables;
        }
        for index in found.into_iter().rev() {
            tables.push(written.remove(index).0);
        }
    }
}

/// The names of the types that are tables seen from a file: those of
/// `TABLES` and the aliases of tables it can name.
fn seen_tables(aliases: &[Alias], krate: &str, file: &str) -> BTreeSet<String> {
    TABLES
        .iter()
        .map(|name| (*name).to_owned())
        .chain(
            aliases
                .iter()
                .filter(|alias| alias.seen_from(krate, file))
                .map(|alias| alias.name.clone()),
        )
        .collect()
}

/// Whether a type, as written, names a table anywhere in it.
fn names_table(type_name: &str, tables: &BTreeSet<String>) -> bool {
    type_name
        .split(|character: char| !is_word(character as u8) || !character.is_ascii())
        .any(|word| tables.contains(word))
}

/// The brace or the parenthesis that opens the fields of an item whose
/// keyword stands at `start`, past its name, its generics and a
/// visibility written after them, as `parts!` writes that of its mark,
/// `pub(crate) Mark {`.
fn body_open(code: &str, start: usize, end: usize) -> Option<usize> {
    let mut angles = 0_i32;
    for (index, character) in code[start..end].char_indices() {
        match character {
            '<' => angles += 1,
            '>' => angles -= 1,
            '(' if code[..start + index].ends_with("pub") => {}
            '{' | '(' if angles == 0 => return Some(start + index),
            ';' if angles == 0 => return None,
            _ => {}
        }
    }
    None
}

/// Where the fields of a macro's body begin: past its header, the first
/// `;` at depth zero, where it has one.
fn header_end(code: &str, from: usize, to: usize) -> usize {
    let mut depth = 0_i32;
    for (index, character) in code[from..to].char_indices() {
        match character {
            '<' | '(' | '[' | '{' => depth += 1,
            // The arrow of a function type, `->`, closes nothing.
            '>' if code[..from + index].ends_with('-') => {}
            '>' | ')' | ']' | '}' => depth -= 1,
            ';' if depth == 0 => return from + index + 1,
            _ => {}
        }
    }
    from
}

/// The parts between `from` and `to` split at the commas at depth zero of
/// their brackets, each with where it begins.
fn parts(code: &str, from: usize, to: usize) -> Vec<(usize, usize)> {
    let mut found = Vec::new();
    let mut depth = 0_i32;
    let mut start = from;
    for (index, character) in code[from..to].char_indices() {
        match character {
            '<' | '(' | '[' | '{' => depth += 1,
            // The arrow of a function type, `->`, closes nothing.
            '>' if code[..from + index].ends_with('-') => {}
            '>' | ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                found.push((start, from + index));
                start = from + index + 1;
            }
            _ => {}
        }
    }
    found.push((start, to));
    found
        .into_iter()
        .filter(|(start, end)| !code[*start..*end].trim().is_empty())
        .collect()
}

/// Where the text of a part begins, past its blanks.
fn first(code: &str, start: usize, end: usize) -> usize {
    let part = &code[start..end];
    start + (part.len() - part.trim_start().len())
}

/// The fields between `from` and `to` whose type is a table, each with
/// where its declaration begins: named (`name: type`) or, where
/// `positional` and the field has no name, by its place (`0`, `1`). A
/// field type is read at depth zero of its brackets, so one written over
/// several lines is one.
fn fields_of(
    code: &str,
    from: usize,
    to: usize,
    tables: &BTreeSet<String>,
    positional: bool,
    found: &mut Vec<(String, usize)>,
) {
    for (place, (start, end)) in parts(code, from, to).into_iter().enumerate() {
        let at = first(code, start, end);
        let declared = code[start..end].trim();
        // Past its visibility, `pub`, `pub(crate)` or `pub(in path)`, whose
        // path holds colons of its own.
        let declared = match declared.strip_prefix("pub") {
            Some(rest) if rest.starts_with('(') => {
                rest.split_once(')').map_or(rest, |(_, declared)| declared)
            }
            Some(rest) => rest,
            None => declared,
        };
        let named = declared
            .split_once(':')
            .filter(|(name, rest)| {
                !rest.starts_with(':')
                    && name.trim().bytes().all(is_word)
                    && !name.trim().is_empty()
            })
            .map(|(name, type_name)| (name.trim().to_owned(), type_name));
        let Some((name, type_name)) =
            named.or_else(|| positional.then(|| (place.to_string(), declared)))
        else {
            continue;
        };
        if names_table(type_name, tables) {
            found.push((name, at));
        }
    }
}

/// The fields of the variants of an enum between `from` and `to` whose
/// type is a table, each named `Variant.field`.
fn variants_of(
    code: &str,
    from: usize,
    to: usize,
    tables: &BTreeSet<String>,
    found: &mut Vec<(String, usize)>,
) {
    let bytes = code.as_bytes();
    for (start, end) in parts(code, from, to) {
        let at = first(code, start, end);
        let Some(open) = code[at..end].find(['{', '(']).map(|open| at + open) else {
            continue;
        };
        let variant = text::word_at(code, at).to_owned();
        let close = closing(bytes, open) - 1;
        let mut fields = Vec::new();
        fields_of(code, open + 1, close, tables, true, &mut fields);
        found.extend(
            fields
                .into_iter()
                .map(|(field, at)| (format!("{variant}.{field}"), at)),
        );
    }
}
