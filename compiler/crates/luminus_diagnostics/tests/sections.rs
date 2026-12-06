//! A diagnostic names the one section of its rule (`language/errors.md`).
//! A maker that writes a code of several sections, `Code::Name` as the
//! first argument of `Diagnostic::new` or of `error`, names its section in
//! the same expression (`found_by`, `error_found_by`). One that names none
//! is refused here in the commit that writes it, whether or not a program
//! reaches it. The sources are read as the tidy reads them
//! (`luminus_tidy`, `workspace.rs`); the codes are this crate's own.
//!
//! Time: O(the bytes of the sources).

use luminus_diagnostics::Code;
use luminus_tidy::text::closing;
use luminus_tidy::workspace::Workspace;
use std::path::Path;

#[test]
fn a_maker_of_a_code_of_several_sections_names_one() {
    let compiler = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let workspace = Workspace::read(&compiler);
    let several: Vec<String> = Code::all()
        .filter(|code| code.rules().len() > 1)
        .map(|code| format!("{code:?}"))
        .collect();
    let mut found = Vec::new();
    for (_, file) in workspace.files() {
        let code = &file.code;
        let bytes = code.as_bytes();
        for maker in ["Diagnostic::new(", ".error("] {
            let mut from = 0;
            while let Some(at) = code[from..].find(maker) {
                let open = from + at + maker.len() - 1;
                from = open + 1;
                let close = closing(bytes, open);
                let first = code[open + 1..close - 1].split(',').next().unwrap_or("");
                let Some(name) = first.trim().strip_prefix("Code::") else {
                    continue;
                };
                if !several.iter().any(|several| several == name) {
                    continue;
                }
                let named = maker == "Diagnostic::new("
                    && code[close..].trim_start().starts_with(".found_by(");
                if !named {
                    found.push(format!("{}: {maker}Code::{name}", file.name));
                }
            }
        }
    }
    assert!(
        workspace.crates.len() > 20,
        "the crates are read from {compiler:?}"
    );
    assert!(
        found.is_empty(),
        "a code of several sections made with none named: {found:?}"
    );
}
