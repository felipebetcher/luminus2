//! What the types refuse in a `#[waits]` function, and that the error
//! names the cause. Each program of `tests/refused/` says what it writes
//! wrong in its first lines, and each line `//! refused: TEXT` is a text
//! the compiler's errors must hold.
//!
//! Each program is checked by cargo as a binary of a package of its own,
//! which depends on this crate by its path, under `target/refused/`.
//! That package keeps its own build, so the first run checks this crate
//! and its dependencies once more, and each run after checks only the
//! programs.

use std::path::{Path, PathBuf};
use std::process::Command;

#[test]
fn each_mistake_is_refused_and_named() {
    let crate_directory = Path::new(env!("CARGO_MANIFEST_DIR"));
    let workspace = crate_directory.join("../..");
    let package = workspace.join("target/refused");
    let binaries = package.join("src/bin");
    std::fs::create_dir_all(&binaries).expect("the package of the programs is made");
    let manifest = format!(
        "[package]\nname = \"refused\"\nedition = \"2024\"\nversion = \"0.0.0\"\npublish = false\n\n\
         [workspace]\n\n[dependencies]\nluminus_rules = {{ path = {:?} }}\n",
        crate_directory.display().to_string()
    );
    std::fs::write(package.join("Cargo.toml"), manifest).expect("the manifest is written");
    if !package.join("Cargo.lock").exists() {
        std::fs::copy(workspace.join("Cargo.lock"), package.join("Cargo.lock"))
            .expect("the versions of the workspace are kept");
    }
    let mut programs: Vec<PathBuf> = std::fs::read_dir(crate_directory.join("tests/refused"))
        .expect("the programs are read")
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "rs"))
        .collect();
    programs.sort();
    assert!(!programs.is_empty(), "there are programs to refuse");
    for program in &programs {
        let name = program.file_stem().expect("a program has a name");
        std::fs::copy(
            program,
            binaries.join(program.file_name().expect("a file name")),
        )
        .expect("the program is copied");
        let text = std::fs::read_to_string(program).expect("the program is read");
        let wanted: Vec<&str> = text
            .lines()
            .filter_map(|line| line.strip_prefix("//! refused: "))
            .collect();
        assert!(!wanted.is_empty(), "{name:?} says what is refused");
        let output = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_owned()))
            .args(["check", "--offline", "--quiet", "--color", "never", "--bin"])
            .arg(name)
            .current_dir(&package)
            .env("CARGO_TARGET_DIR", package.join("target"))
            .output()
            .expect("cargo runs");
        let errors = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{name:?} is refused");
        for text in wanted {
            assert!(
                errors.contains(text),
                "{name:?} is refused with {text:?}; the errors were:\n{errors}"
            );
        }
    }
}
