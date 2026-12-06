//! A limit only refuses (`CLAUDE.md`). Each integer constant of the
//! sources is said, by a mark on it, on a constant above it in its run
//! (the constants and their comments with no blank line between), or on
//! the module or `impl` that holds it, `// tidy(constant): <what it is>`,
//! to be a bound and what it
//! refuses at ("a bound: ..."), or why no answer depends on it ("a mark:
//! ...", "tuning: ...", what it numbers). A constant that would stand for
//! a bound is refused until it is said which. The count of the rule is of
//! the constants said, so a constant added under a mark is counted too.
//!
//! Time: O(the bytes of the sources), and O(the items of a file) for each
//! constant.

use crate::marks::Ledger;
use crate::text;
use crate::workspace::Workspace;

pub fn check(workspace: &Workspace, ledger: &mut Ledger) {
    for (krate, file) in workspace.files() {
        for (name, at) in integer_constants(&file.code) {
            let mut around: Vec<text::Item> = file
                .items
                .iter()
                .filter(|item| item.line_start <= at && at < item.end)
                .copied()
                .collect();
            around.sort_by_key(|item| item.end - item.line_start);
            // The constants above it in its run, nearest first.
            let mut run = vec![at];
            let mut line = at;
            while line > 0 {
                let above = text::line_start(&file.code, line - 1);
                let text = file.text[above..line].trim();
                if text.is_empty()
                    || !(text.starts_with("//") || is_constant(&file.code[above..line]))
                {
                    break;
                }
                if is_constant(&file.code[above..line]) {
                    run.push(above);
                }
                line = above;
            }
            let said = run
                .into_iter()
                .chain(around.iter().map(|item| item.line_start))
                .any(|line| ledger.excused(krate, file, line, "constant", ""));
            if !said {
                ledger.refuse(
                    "constant",
                    format!(
                        "{}:{}: `{name}`, an integer constant no mark `tidy(constant)` says is a \
                         bound or not",
                        file.name,
                        text::line_of(&file.code, at)
                    ),
                );
            }
        }
    }
}

/// Whether a line of code declares a constant.
fn is_constant(line: &str) -> bool {
    text::item_keyword(line).is_some_and(|(keyword, _)| keyword == "const")
}

/// The names of the integer constants of a text, each with where its
/// line begins.
fn integer_constants(code: &str) -> Vec<(String, usize)> {
    let integers = ["u8", "u16", "u32", "u64", "u128", "usize", "i32", "i64"];
    let mut found = Vec::new();
    let mut start = 0;
    for line in code.split_inclusive('\n') {
        let at = start;
        start += line.len();
        let line = line.trim_start();
        let line = line
            .strip_prefix("pub(crate) ")
            .or_else(|| line.strip_prefix("pub "))
            .unwrap_or(line);
        let Some(rest) = line.strip_prefix("const ") else {
            continue;
        };
        let Some((name, rest)) = rest.split_once(':') else {
            continue;
        };
        let type_name = rest.split('=').next().unwrap_or("").trim();
        if integers.contains(&type_name) {
            found.push((name.trim().to_owned(), at));
        }
    }
    found
}
