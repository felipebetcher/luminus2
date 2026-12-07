//! What the rules run of whoever drives them.
//!
//! - The rules are layers (`compiler/architecture.md`, Who runs the
//!   rules), each a crate of the group `rules` but the top, its facade. A
//!   crate's boundary keeps it from naming one above, and what a lower
//!   crate offers only the layers above is the trait of its layer
//!   (`<Layer>ForRules`), which the facade does not re-export, so whoever
//!   drives the rules cannot name it, and it is not scanned.
//! - No public function of the rules a driver can name takes code of
//!   whoever drives it, a closure, a function or a name of one, but the
//!   brackets: a function generic over the driver (`Driver`), whose code is
//!   given the driver alone (`FnOnce(&mut D`), so it is closed on every
//!   path and the code reaches nothing of the rules but what the driver
//!   lends (`log.rs`, `Driver`). Everywhere else the rules answer and call
//!   nothing of whoever drives them, which runs its own code inside a
//!   bracket, advances a step, or gives data, as the facts of a judgment
//!   are given (`judgment.rs`). A function that may is marked with why,
//!   `// tidy(handed_code): <why>`. What a driver can name is what the
//!   facade re-exports, and the methods of a layer (`tidy(layer)`). A crate
//!   outside the rules whose functions the rules hand on, as the levels
//!   they keep, opts in at its root, `//! tidy(scope handed_code)`.
//! - A form of evidence holds no part its rule does not read
//!   (`luminus_rules`, `asked.rs`). The driver of a finished term, the
//!   module that opts in at its top, `//! tidy(scope names_every_part)`,
//!   names every part of each form it reads in one pattern at least: the
//!   one its rule is handed the parts by. So a part added to a form does
//!   not compile there until the driver hands it to a rule, and a rule that
//!   never asks for it is refused by `asked.rs` where a term holds one. A
//!   pattern of `..` alone hands a term to the rule of its form and reads
//!   no part; one that names some parts reads those alone, beside the rule
//!   that reads them all.
//!
//! Time: O(the bytes of the crates of the rules).

use crate::layers;
use crate::marks::Ledger;
use crate::text::{self, closing};
use crate::workspace::{Group, Workspace};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn check(workspace: &Workspace, ledger: &mut Ledger) {
    let driven = given_to_drivers(workspace);
    let layers: BTreeSet<String> = layers::layers(workspace)
        .into_iter()
        .filter(|(group, _)| *group == Group::Rules)
        .map(|(_, name)| name)
        .collect();
    let markers = [
        "impl Fn", "dyn Fn", "FnMut", "FnOnce", "Opens<", "Stops<", "Ranks",
    ];
    for (krate, file) in workspace.files() {
        let rules = krate.group == Group::Rules;
        if !rules && !ledger.opted_in(krate, file, "handed_code") {
            continue;
        }
        let code = &file.code;
        let types = text::impl_types(code);
        // A crate of the rules beneath the top, which whoever drives the
        // rules depends on not at all; the crates opted in it depends on.
        let lower = rules && !krate.facade;
        for offset in text::starts(code, "pub fn ") {
            let named = types
                .iter()
                .find(|(open, close, _)| *open < offset && offset < *close)
                .map(|(_, _, type_name)| type_name.as_str());
            let signature = &code[offset..];
            let end = signature.find(['{', ';']).unwrap_or(signature.len());
            let signature = &signature[..end];
            let function = text::word_at(signature, "pub fn ".len());
            let compact: String = signature.chars().filter(|c| !c.is_whitespace()).collect();
            let bracket = compact.contains("D:Driver<'s>")
                && compact.matches("FnOnce(").count() == 1
                && compact.matches("FnOnce(&mutD").count() == 1
                && !["implFn(", "dynFn", "FnMut", "Opens<", "Stops<", "Ranks"]
                    .iter()
                    .any(|marker| compact.contains(marker));
            let reached = !lower
                || match named {
                    Some(type_name) => layers.contains(type_name) || driven.contains(type_name),
                    None => driven.contains(function),
                };
            if markers.iter().any(|marker| signature.contains(marker))
                && !bracket
                && reached
                && !ledger.excused(
                    krate,
                    file,
                    text::line_start(code, offset),
                    "handed_code",
                    "",
                )
            {
                ledger.refuse(
                    "handed_code",
                    format!(
                        "{}:{}: `{function}` takes code of whoever drives the rules, with no \
                         mark `tidy(handed_code)`",
                        file.name,
                        text::line_of(code, offset)
                    ),
                );
            }
        }
    }
    names_every_part(workspace, ledger);
}

/// The names the facade of the rules gives whoever drives them from the
/// crates beneath it: each name its `pub use` lines end in.
fn given_to_drivers(workspace: &Workspace) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    let Some(facade) = workspace.facade_of(Group::Rules) else {
        return names;
    };
    for file in facade.files.iter().filter(|file| file.is_root()) {
        let mut rest = file.code.as_str();
        while let Some(at) = rest.find("pub use ") {
            let end = rest[at..].find(';').map_or(rest.len(), |end| at + end);
            let statement = &rest[at + "pub use ".len()..end];
            for word in statement.split(|c: char| !(c.is_alphanumeric() || c == '_')) {
                if !word.is_empty() {
                    names.insert(word.to_owned());
                }
            }
            rest = &rest[end..];
        }
    }
    names
}

fn names_every_part(workspace: &Workspace, ledger: &mut Ledger) {
    let mut drivers = 0;
    for (krate, file) in workspace.files() {
        if !ledger.opted_in(krate, file, "names_every_part") {
            continue;
        }
        drivers += 1;
        let code = &file.code;
        let bytes = code.as_bytes();
        // Each form read with braces, and whether a pattern names every part.
        let mut whole: BTreeMap<&str, bool> = BTreeMap::new();
        let mut from = 0;
        while let Some(at) = code[from..].find("Form::") {
            from += at + 6;
            let name = text::word_at(code, from);
            let after = from + name.len();
            if !code[after..].trim_start().starts_with('{') {
                continue;
            }
            let open = after + code[after..].find('{').expect("a brace follows");
            let close = closing(bytes, open);
            *whole.entry(name).or_default() |= !code[open..close].contains("..");
        }
        for (name, whole) in whole {
            if !whole {
                ledger.refuse(
                    "names_every_part",
                    format!(
                        "{}: no pattern of the driver names every part of `Form::{name}`",
                        file.name
                    ),
                );
            }
        }
    }
    if drivers == 0 {
        ledger.refuse(
            "names_every_part",
            "no module opts into `names_every_part`".to_owned(),
        );
    }
}
