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
//! - a base taken from its record, by the elaborator's core, is the base
//!   checked: a run over it reports what a run over the base checked
//!   does, and a record of other files or cut short is refused;
//! - the queue of a run: a chain of things runs on the caller's thread
//!   alone, and things side by side on several.

use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::thread::ThreadId;

use luminus_cli::{Base, Elaborator, Sources, available_threads, check, in_order};
use luminus_diagnostics::Sources as _;
use luminus_kernel::Limits;
use luminus_structures::{Map, Set};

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
    Sources::load(&roots, &paths, &Map::default(), 4).expect("the files are read")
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
    let library = Sources::load(&roots, &[folder.join("lib")], &Map::default(), 4)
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
    // A kernel that does not stand on the base takes nothing from it.
    let kernel = luminus_kernel::Kernel::new(Limits::default());
    assert_eq!(luminus_cli::check_with(&sources, &kernel, &base).taken(), 0);
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn a_base_taken_from_its_record_is_the_base_checked() {
    const LENGTH: usize = 20;
    let folder = folder("record");
    chain(&folder, LENGTH);
    let roots = vec![("lib".to_owned(), folder.join("lib"))];
    let library = Sources::load(&roots, &[folder.join("lib")], &Map::default(), 4)
        .expect("the files are read");
    let limits = Limits::default();
    let (checked, report, record) = Base::new_recorded(&library, limits);
    let record = record.expect("the core's blocks have records");
    let again = |name: &str| name == "value";
    let (taken, taken_report, agains) =
        Base::from_record(&library, limits, &record, &again, None).expect("the record is read");
    assert_eq!(taken_report.diagnostics(), report.diagnostics());
    assert_eq!(taken_report.blocks(), report.blocks());
    // Each block that writes `value` is elaborated again, one a link,
    // and says what its record says.
    assert_eq!(agains.len(), LENGTH);
    assert!(agains.iter().all(|again| again.same));
    let last = LENGTH - 1;
    write(
        &folder.join("main.lus"),
        &format!("top: lib.link_0.Flag = lib.link_{last}.value;\nother = lib.broken.wrong;\n"),
    );
    let sources = load(&folder, "main.lus");
    let over_checked = checked.check(&sources);
    let over_taken = taken.check(&sources);
    assert_eq!(over_taken.taken(), over_checked.taken());
    assert_eq!(over_taken.diagnostics(), over_checked.diagnostics());
    let unsaid = |report: &luminus_cli::Report| {
        let unsaid = report.unsaid().iter();
        unsaid
            .map(|unsaid| (unsaid.place, unsaid.why.clone()))
            .collect::<Vec<_>>()
    };
    assert_eq!(unsaid(&over_taken), unsaid(&over_checked));
    // The record of a library whose text changed, or cut short, is not
    // read.
    let fresh = |name: &str| name.is_empty();
    assert!(
        Base::from_record(&library, limits, &record[..record.len() - 1], &fresh, None).is_err()
    );
    write(
        &folder.join("lib/link_3.lus"),
        "public Flag = lib.link_2.Flag;\n",
    );
    let changed = Sources::load(&roots, &[folder.join("lib")], &Map::default(), 4)
        .expect("the files are read");
    assert!(Base::from_record(&changed, limits, &record, &fresh, None).is_err());
    // A base checked by the core alone is the one the record holds.
    let (alone, _) = Base::new_by(&library, limits, Elaborator::Core);
    assert_eq!(
        alone.check(&sources).diagnostics(),
        over_taken.diagnostics()
    );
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

/// The threads `in_order` ran the things on, each thing waiting on
/// those `waits_on` lists.
fn threads_of(waits_on: &[Vec<usize>]) -> Set<ThreadId> {
    let rank = vec![0; waits_on.len()];
    let seen = Mutex::new(Set::default());
    let done = in_order(
        waits_on,
        &rank,
        available_threads(),
        0usize,
        |_, _| (),
        |()| {
            seen.lock().unwrap().insert(std::thread::current().id());
            // Long enough that a thing side by side with it is taken by
            // another thread.
            std::thread::sleep(std::time::Duration::from_micros(200));
        },
        |_, (), done| *done += 1,
    );
    assert_eq!(done, waits_on.len());
    seen.into_inner().unwrap()
}

#[test]
fn a_chain_of_things_starts_no_thread() {
    let chain: Vec<Vec<usize>> = (0..2000)
        .map(|thing| if thing == 0 { vec![] } else { vec![thing - 1] })
        .collect();
    let threads = threads_of(&chain);
    assert_eq!(threads, Set::from_iter([std::thread::current().id()]));
    if available_threads() > 1 {
        let side_by_side: Vec<Vec<usize>> = vec![Vec::new(); 64];
        assert!(threads_of(&side_by_side).len() > 1);
    }
}
