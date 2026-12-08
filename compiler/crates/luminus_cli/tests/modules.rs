//! What no program of `tests/` shows of modules: a run whose size is
//! its point, written to a folder of its own and checked through the
//! library.
//!
//! - a chain of modules as long as a run may be deep, which the order
//!   and the load walk with stacks of their own;
//! - a module of many `public` names of which a file reads one: the
//!   file pays for the name it reads;
//! - the order of a report: a module after those it reaches, and ties
//!   by path;
//! - a run over a base takes each module of it that is the same, and
//!   checks again a module that changed and every module above it;
//! - a module a run over a base reaches through a root is kept in the
//!   base, and another run that reaches it takes it.

use std::fmt::Write;
use std::path::{Path, PathBuf};

use luminus_backend::Target;
use luminus_cli::{Base, Sources, check};
use luminus_diagnostics::Sources as _;
use luminus_rules::Limits;
use luminus_structures::Map;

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
    Sources::load(&roots, &paths, &Map::default(), Target::Arm64Apple, 4)
        .expect("the files are read")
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
    // `b` reaches `a`, `c` reaches nothing, and the file named rests on
    // the error of each: `a` and `c` stand first, by path, then `b`, then
    // the file.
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
        "first = lib.c.third;\nsecond = lib.b.other;\nthird = lib.a.wrong;\nlast: Unknown = last;\n",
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

/// Writes a chain of modules under `lib`, each reading the one below,
/// and a module with an error that the chain does not reach.
fn chain(folder: &Path, length: usize) {
    write(
        &folder.join("lib/link_0.lus"),
        "public Flag = type { public Up, public Down };\npublic value: Flag = .Up;\n",
    );
    for link in 1..length {
        let below = link - 1;
        write(
            &folder.join(format!("lib/link_{link}.lus")),
            &format!(
                "public Flag = lib.link_{below}.Flag;\npublic value: Flag = lib.link_{below}.value;\n"
            ),
        );
    }
    write(
        &folder.join("lib/broken.lus"),
        "public wrong: Missing = wrong;\n",
    );
}

#[test]
fn a_run_over_a_base_takes_each_module_that_is_the_same() {
    const LENGTH: usize = 100;
    const CHANGED: usize = 60;
    let folder = folder("base");
    chain(&folder, LENGTH);
    let roots = vec![("lib".to_owned(), folder.join("lib"))];
    let library = Sources::load(
        &roots,
        &[folder.join("lib")],
        &Map::default(),
        Target::Arm64Apple,
        4,
    )
    .expect("the files are read");
    let (base, _) = Base::new(&library, Limits::default());
    let last = LENGTH - 1;
    write(
        &folder.join("main.lus"),
        &format!("top: lib.link_0.Flag = lib.link_{last}.value;\nother = lib.broken.wrong;\n"),
    );
    // Every module is the base's, and what the run reports is what a
    // run with no base reports, the error of `broken` at its number in
    // this run.
    let sources = load(&folder, "main.lus");
    let over = base.check(&sources);
    let alone = check(&sources);
    assert_eq!(over.taken(), LENGTH + 1);
    assert_eq!(alone.taken(), 0);
    assert_eq!(over.diagnostics(), alone.diagnostics());
    assert_eq!(over.diagnostics().len(), 1, "the error of `broken`");
    // A link that changed is checked again, and so is every link above
    // it, which reads it; those below are taken.
    write(
        &folder.join(format!("lib/link_{CHANGED}.lus")),
        &format!(
            "public Flag = lib.link_{}.Flag;\n\npublic value: Flag = .Down;\n",
            CHANGED - 1
        ),
    );
    let sources = load(&folder, "main.lus");
    let over = base.check(&sources);
    assert_eq!(over.taken(), CHANGED + 1, "the links below and `broken`");
    assert_eq!(over.diagnostics(), check(&sources).diagnostics());
    // A admissions that does not stand on the base takes nothing from it.
    let admissions = luminus_rules::Admissions::new(Limits::default());
    assert_eq!(
        luminus_cli::check_with(&sources, &admissions, &base).taken(),
        0
    );
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn a_module_reached_through_a_root_is_checked_once_over_a_base() {
    const LENGTH: usize = 40;
    const CHANGED: usize = 25;
    let folder = folder("reached");
    chain(&folder, LENGTH);
    let last = LENGTH - 1;
    let base = Base::none(Limits::default());
    // The first run checks each link it reaches, and the base keeps it.
    write(
        &folder.join("first.lus"),
        &format!("top: lib.link_{last}.Flag = lib.link_{last}.value;\n"),
    );
    let first = load(&folder, "first.lus");
    let report = base.check(&first);
    assert_eq!(report.taken(), 0);
    assert_eq!(report.checked_of_roots().len(), LENGTH);
    // Another program that reaches the same links takes each, and stands
    // on the blocks its check admitted: it says what a run alone says.
    write(
        &folder.join("second.lus"),
        &format!("other: lib.link_{last}.Flag = .Down;\nsame = lib.link_{last}.value;\n"),
    );
    let second = load(&folder, "second.lus");
    let report = base.check(&second);
    assert_eq!(report.taken(), LENGTH);
    assert!(report.checked_of_roots().is_empty());
    assert_eq!(report.diagnostics(), check(&second).diagnostics());
    // A link that changed is checked again, and each link above it; the
    // base keeps those too, beside the first.
    write(
        &folder.join(format!("lib/link_{CHANGED}.lus")),
        &format!(
            "public Flag = lib.link_{}.Flag;\n\npublic value: Flag = .Down;\n",
            CHANGED - 1
        ),
    );
    let changed = load(&folder, "first.lus");
    let report = base.check(&changed);
    assert_eq!(report.taken(), CHANGED);
    assert_eq!(report.checked_of_roots().len(), LENGTH - CHANGED);
    assert_eq!(report.diagnostics(), check(&changed).diagnostics());
    let report = base.check(&load(&folder, "second.lus"));
    assert_eq!(report.taken(), LENGTH);
    let _ = std::fs::remove_dir_all(&folder);
}

/// A module of a root that a path of a run names is the module a later
/// run reaches through the root: the base keeps it once checked, as the
/// file of a library is checked as a program and reached by others.
#[test]
fn a_module_of_a_root_a_path_names_is_checked_once_over_a_base() {
    const LENGTH: usize = 10;
    let folder = folder("named");
    chain(&folder, LENGTH);
    let last = LENGTH - 1;
    let base = Base::none(Limits::default());
    let named = load(&folder, &format!("lib/link_{last}.lus"));
    let report = base.check(&named);
    assert_eq!(report.taken(), 0);
    assert_eq!(report.checked_of_roots().len(), LENGTH);
    write(
        &folder.join("first.lus"),
        &format!("top: lib.link_{last}.Flag = lib.link_{last}.value;\n"),
    );
    let first = load(&folder, "first.lus");
    let report = base.check(&first);
    assert_eq!(report.taken(), LENGTH);
    assert!(report.checked_of_roots().is_empty());
    assert_eq!(report.diagnostics(), check(&first).diagnostics());
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn a_ladder_of_thousands_of_modules_is_checked() {
    // Two modules at each height, each reading both below: a run a
    // height at a time would wait at each rung for the slower of two.
    const RUNGS: usize = 1500;
    let folder = folder("ladder");
    write(
        &folder.join("lib/flag.lus"),
        "public Flag = type { public Up, public Down };\npublic value: Flag = .Up;\n",
    );
    for side in ["left", "right"] {
        write(
            &folder.join(format!("lib/{side}_0.lus")),
            "public Flag = lib.flag.Flag;\npublic value: Flag = lib.flag.value;\n",
        );
    }
    for rung in 1..RUNGS {
        let below = rung - 1;
        for side in ["left", "right"] {
            write(
                &folder.join(format!("lib/{side}_{rung}.lus")),
                &format!(
                    "public Flag = lib.left_{below}.Flag;\n\
                     public value: Flag = lib.right_{below}.value;\n"
                ),
            );
        }
    }
    let last = RUNGS - 1;
    write(
        &folder.join("main.lus"),
        &format!("top: lib.left_0.Flag = lib.left_{last}.value;\n"),
    );
    let sources = load(&folder, "main.lus");
    assert_eq!(sources.files().len(), 2 * RUNGS + 1);
    let report = check(&sources);
    assert!(report.diagnostics().is_empty(), "the ladder is accepted");
    assert!(report.not_checked().is_empty());
    let _ = std::fs::remove_dir_all(&folder);
}
