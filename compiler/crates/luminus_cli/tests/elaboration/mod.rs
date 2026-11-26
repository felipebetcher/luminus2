//! The net `core`: the elaborator's core held against the marks of the
//! programs (`tests/CLAUDE.md`), with no run of today's elaborator or
//! kernel. The library is checked once by the core (`Elaborator::Core`),
//! and each program over it; each block is proposed by the core and
//! admitted by the checker, and the names of the blocks after it are those
//! the core gave (`luminus_elaboration::elaborate`).
//!
//! A program passes where what the core reports is exactly what its marks
//! say, as in the net of programs, and it found nothing that no diagnostic
//! says (`Report::unsaid`). Its fixes and its tunings are not checked
//! here.
//!
//! The net writes each program that fails with how, then the count of the
//! programs that pass in each folder of `tests/`, then each way a program
//! fails with the programs that fail so, a program counted once for each:
//! a code reported and not marked, marked and not reported, or with other
//! data, and what the core found and no code says, by its kind and its
//! name (`luminus_names::Unsayable`); then how many of the library's
//! blocks stand under the core. A way whose place is in the library is
//! written `library:`: the program rests on a definition of the library
//! the core did not stand. It fails where a program fails.
//!
//! ```text
//! cargo test -p luminus_cli --test programs -- net=core [FILTER]...
//! ```

use std::process::ExitCode;
use std::sync::{Arc, OnceLock};

use luminus_cli::{Base, Elaborator, available_threads, in_parallel};
use luminus_kernel::Limits;
use luminus_structures::Map;

use crate::runner::{self, Checked, Program, caught, on_large_stack};

/// The library, checked once by the core, under the default limits,
/// with how many of its blocks the core elaborated and how many stood.
fn base() -> (Arc<Base>, (usize, usize)) {
    static BASE: OnceLock<(Arc<Base>, (usize, usize))> = OnceLock::new();
    let (base, blocks) = BASE.get_or_init(|| {
        let sources = runner::base_sources();
        let (base, report) = Base::new_by(&sources, Limits::default(), Elaborator::Core);
        (Arc::new(base), report.blocks())
    });
    (Arc::clone(base), *blocks)
}

/// What the net found of one program: how it fails, written, and the
/// kind of each way it does; nothing where it passes.
struct Found {
    how: String,
    kinds: Vec<String>,
}

/// Holds the programs the filters name against their marks, the core
/// checking them, and writes what it found.
pub fn run(filters: &[String]) -> ExitCode {
    let programs: Vec<(String, std::path::PathBuf)> = runner::programs(filters)
        .into_iter()
        .filter(|(name, _)| !name.starts_with("syntax/"))
        .collect();
    if programs.is_empty() {
        eprintln!("no program under tests/ matches, but in syntax/");
        return ExitCode::FAILURE;
    }
    // A panic is written with its program, not when it happens.
    std::panic::set_hook(Box::new(|_| {}));
    let found = in_parallel(&programs, available_threads(), |(name, path)| {
        on_large_stack(|| {
            caught(|| checked(name, path)).unwrap_or_else(|message| {
                Ok(Found {
                    how: format!("  the compiler panicked: {message}\n"),
                    kinds: vec!["panicked".to_owned()],
                })
            })
        })
        .unwrap_or_else(|how| Found {
            how,
            kinds: vec!["not read".to_owned()],
        })
    });
    // The count in each folder, and the programs that fail each way.
    let mut folders: Map<&str, (usize, usize)> = Map::default();
    let mut ways: Map<&str, Vec<&str>> = Map::default();
    let mut failed = 0;
    for ((name, _), found) in programs.iter().zip(&found) {
        let folder = name.split('/').next().unwrap_or(name);
        let count = folders.entry(folder).or_default();
        count.0 += 1;
        if found.how.is_empty() {
            count.1 += 1;
            continue;
        }
        failed += 1;
        eprintln!("FAILED {name}\n{}", found.how);
        let mut kinds: Vec<&str> = found.kinds.iter().map(String::as_str).collect();
        kinds.sort_unstable();
        kinds.dedup();
        for kind in kinds {
            ways.entry(kind).or_default().push(name);
        }
    }
    let mut folders: Vec<(&str, (usize, usize))> = folders.into_iter().collect();
    folders.sort_unstable();
    eprintln!("core: the programs that pass, by folder");
    for (folder, (programs, passed)) in &folders {
        eprintln!("  {folder}\t{passed}/{programs}");
    }
    let mut ways: Vec<(&str, Vec<&str>)> = ways.into_iter().collect();
    ways.sort_unstable_by(|a, b| b.1.len().cmp(&a.1.len()).then(a.0.cmp(b.0)));
    eprintln!("core: how the programs fail, each program once for each way");
    for (way, names) in &ways {
        eprintln!("  {}\t{way}", names.len());
    }
    let (blocks, stood) = base().1;
    eprintln!("core: of the library's {blocks} blocks, {stood} stand");
    eprintln!(
        "core: {} programs, {} pass, {failed} fail",
        programs.len(),
        programs.len() - failed
    );
    if failed == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// Checks one program with the core over its library, and holds the
/// report against the marks.
fn checked(name: &str, path: &std::path::Path) -> Result<Found, String> {
    let program = Program::new(name, path)?;
    let sources = program.sources(&Map::default())?;
    let report = base().0.check(&sources);
    let checked = Checked {
        program: &program,
        sources,
        report,
    };
    let (mut how, mut kinds) = crate::against_marks(&program, &checked)?;
    let library = runner::real(&runner::library());
    for diagnostic in checked.report.diagnostics() {
        // An error of the library a program rests on is the library's.
        let (file, _) = checked.marked_at(diagnostic.place);
        if file.starts_with(&library) {
            kinds.retain(|kind| *kind != format!("reported {}", diagnostic.code));
            kinds.push(format!("library: {}", diagnostic.code));
        }
    }
    for unsaid in checked.report.unsaid() {
        let (file, line) = checked.marked_at(unsaid.place);
        let of_library = file.starts_with(&library);
        let file = file.file_name().unwrap_or_default().to_string_lossy();
        let (kind, what) = (unsaid.why.kind(), unsaid.why.what());
        how.push_str(&format!("  {file}, line {line}: {kind}: {what}\n"));
        // A run that stopped is counted by why, up to what it holds.
        let what = what.split([':', '(', '{']).next().unwrap_or(what).trim();
        let whose = if of_library { "library: " } else { "" };
        kinds.push(format!("{whose}{kind}: {what}"));
    }
    Ok(Found { how, kinds })
}
