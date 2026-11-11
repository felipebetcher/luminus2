//! What no program of `tests/` shows of modules: a run whose size is
//! its point, written to a folder of its own and checked through the
//! library.
//!
//! - a chain of modules as long as a run may be deep, which the order
//!   and the load walk with stacks of their own;
//! - a module of many `public` names of which a file reads one: the
//!   file pays for the name it reads;
//! - the order of a report: a module after those it reaches, and ties
//!   by path.

use std::collections::HashMap;
use std::fmt::Write;
use std::path::{Path, PathBuf};

use luminus_cli::{Sources, check};
use luminus_diagnostics::Sources as _;

/// A folder of this test's own, emptied.
fn folder(name: &str) -> PathBuf {
    let folder =
        std::env::temp_dir().join(format!("luminus-modules-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).expect("a folder for the test");
    folder
}

fn write(path: &Path, text: &str) {
    std::fs::create_dir_all(path.parent().expect("a file is in a folder")).expect("a folder");
    std::fs::write(path, text).expect("a file is written");
}

fn load(folder: &Path, main: &str) -> Sources {
    let roots = vec![("lib".to_owned(), folder.join("lib"))];
    let paths = vec![folder.join(main)];
    Sources::load(&roots, &paths, &HashMap::new(), 4).expect("the files are read")
}

#[test]
fn a_chain_of_thousands_of_modules_is_checked() {
    const LENGTH: usize = 3000;
    let folder = folder("chain");
    write(
        &folder.join("lib/link_0.lus"),
        "public Flag = type { public Up, public Down };\npublic value: Flag = .Up;\n",
    );
    for link in 1..LENGTH {
        let below = link - 1;
        write(
            &folder.join(format!("lib/link_{link}.lus")),
            &format!(
                "public Flag = lib.link_{below}.Flag;\npublic value: Flag = lib.link_{below}.value;\n"
            ),
        );
    }
    let last = LENGTH - 1;
    write(
        &folder.join("main.lus"),
        &format!("top: lib.link_0.Flag = lib.link_{last}.value;\n"),
    );
    let sources = load(&folder, "main.lus");
    assert_eq!(sources.files().len(), LENGTH + 1);
    let report = check(&sources);
    assert!(report.diagnostics().is_empty(), "the chain is accepted");
    assert!(report.not_checked().is_empty());
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn a_file_reads_one_name_of_a_module_of_thousands() {
    const NAMES: usize = 20_000;
    let folder = folder("wide");
    let mut wide = String::from("public Flag = type { public Up, public Down };\n");
    for name in 0..NAMES {
        writeln!(wide, "public name_{name}: Flag = .Up;").unwrap();
    }
    write(&folder.join("lib/wide.lus"), &wide);
    // Many files that each read one name: none copies the module.
    for reader in 0..200 {
        write(
            &folder.join(format!("lib/reader_{reader}.lus")),
            &format!(
                "public read: lib.wide.Flag = lib.wide.name_{};\n",
                reader * 97
            ),
        );
    }
    let mut main = String::new();
    for reader in 0..200 {
        writeln!(
            main,
            "read_{reader}: lib.wide.Flag = lib.reader_{reader}.read;"
        )
        .unwrap();
    }
    write(&folder.join("main.lus"), &main);
    let sources = load(&folder, "main.lus");
    let report = check(&sources);
    assert!(report.diagnostics().is_empty(), "every name is found");
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn a_report_is_in_the_order_of_the_modules() {
    let folder = folder("order");
    // `b` reaches `a`, `c` reaches nothing, and the file named reaches
    // both: `a` and `c` stand first, by path, then `b`, then the file.
    write(
        &folder.join("lib/a.lus"),
        "public wrong: Missing = wrong;\n",
    );
    write(
        &folder.join("lib/b.lus"),
        "public other: Absent = lib.a.wrong;\n",
    );
    write(
        &folder.join("lib/c.lus"),
        "public third: Nothing = third;\n",
    );
    write(
        &folder.join("main.lus"),
        "first = lib.c.third;\nsecond = lib.b.other;\nlast: Unknown = last;\n",
    );
    let sources = load(&folder, "main.lus");
    let report = check(&sources);
    let files: Vec<String> = report
        .diagnostics()
        .iter()
        .map(|diagnostic| {
            let path = sources.source(diagnostic.place.file).path;
            Path::new(path)
                .file_name()
                .expect("a file has a name")
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    assert_eq!(files, ["a.lus", "c.lus", "b.lus", "main.lus"]);
    let _ = std::fs::remove_dir_all(&folder);
}
