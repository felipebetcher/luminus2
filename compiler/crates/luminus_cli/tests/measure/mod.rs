//! The net `measure`: the elaborator's core measured against today's
//! (`luminus_elaboration::measure`), each definition once, read by
//! `scratchpad/kernel-on-machine/measure.py`.
//!
//! The library is a program of this net, named `library`: the base of
//! the library every program is checked over (`runner::base`), checked
//! again and measured. A module of the base a program reaches is taken
//! from the base, so it is neither checked nor measured again; any other
//! module the program reaches, of the library or its own, is checked in
//! its run and measured there. A filter names programs as in the other
//! nets, `library` among them.
//!
//! Its options: `measure=FILE`, the file each line is appended to, which
//! the net needs; `seeds=A,B`, the seeds of the orders the core runs in
//! beside the engine's, none where it is not given; `definition=NAME`,
//! only the blocks that hold a statement of that name. The net fails only
//! where a program cannot be read or the compiler panics.
//!
//! Once every unit is measured, the net appends `# heap BYTES` to the
//! file: the most bytes the process held at once on the heap, as the
//! program asked for them (`counting.rs`). On one thread it is the same
//! in every run of the same sources.

use std::path::PathBuf;
use std::process::ExitCode;

use luminus_cli::{Base, Measure, available_threads, in_parallel};
use luminus_kernel::Limits;
use luminus_structures::Map;

use crate::runner::{self, Program, caught, on_large_stack};

mod counting;

/// The library, as a filter of this net names it.
const LIBRARY: &str = "library";

/// Takes the options of the net from the arguments: the measure, where
/// `measure=` is given, or why the options are wrong.
pub fn take(arguments: &mut Vec<String>) -> Result<Option<Measure>, String> {
    let (mut lines, mut seeds, mut definition) = (None, Vec::new(), None);
    let mut wrong = None;
    arguments.retain(|argument| {
        if let Some(file) = argument.strip_prefix("measure=") {
            lines = Some(PathBuf::from(file));
        } else if let Some(written) = argument.strip_prefix("seeds=") {
            for seed in written.split(',').filter(|seed| !seed.is_empty()) {
                match seed.parse() {
                    Ok(seed) => seeds.push(seed),
                    Err(_) => {
                        wrong = Some(format!("`{argument}`: seeds are numbers apart by commas"))
                    }
                }
            }
        } else if let Some(name) = argument.strip_prefix("definition=") {
            definition = Some(name.to_owned());
        } else {
            return true;
        }
        false
    });
    if let Some(wrong) = wrong {
        return Err(wrong);
    }
    match lines {
        Some(lines) => Ok(Some(Measure {
            lines,
            seeds,
            definition,
            heap: &counting::HEAP,
        })),
        None if seeds.is_empty() && definition.is_none() => Ok(None),
        None => Err(
            "`seeds=` and `definition=` are of the net `measure`, which needs `measure=FILE`"
                .to_owned(),
        ),
    }
}

/// Measures the library and the programs the filters name, over the
/// threads of the run, the library first: it is the longest.
pub fn run(filters: &[String], measure: &Measure) -> ExitCode {
    let library = filters.is_empty()
        || filters
            .iter()
            .any(|filter| LIBRARY.contains(filter.as_str()));
    let mut units: Vec<(String, Option<PathBuf>)> = Vec::new();
    if library {
        units.push((LIBRARY.to_owned(), None));
    }
    units.extend(
        runner::programs(filters)
            .into_iter()
            .filter(|(name, _)| !name.starts_with("syntax/"))
            .map(|(name, path)| (name, Some(path))),
    );
    if units.is_empty() {
        eprintln!("no program under tests/ matches, nor the library");
        return ExitCode::FAILURE;
    }
    // A panic is written with its program, not when it happens.
    std::panic::set_hook(Box::new(|_| {}));
    let failed = in_parallel(&units, available_threads(), |(name, path)| {
        on_large_stack(|| {
            caught(|| measured(name, path.as_ref(), measure))
                .unwrap_or_else(|message| Err(format!("  the compiler panicked: {message}\n")))
                .err()
        })
    });
    if let Some(directory) = std::env::var_os("LUMINUS_PROTOTYPE") {
        let path =
            std::path::Path::new(&directory).join(format!("prototype-{}.txt", std::process::id()));
        if let Err(error) = std::fs::write(&path, luminus_structures::prototype::lines()) {
            eprintln!("the prototype's counts are not written: {error}");
        }
    }
    let held = format!("# heap {}\n", counting::HEAP.most());
    let written = std::fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open(&measure.lines)
        .and_then(|mut out| std::io::Write::write_all(&mut out, held.as_bytes()));
    let mut passed = written.is_ok();
    if let Err(error) = written {
        eprintln!("the heap of the measure is not written: {error}");
    }
    for ((name, _), how) in units.iter().zip(failed) {
        if let Some(how) = how {
            passed = false;
            eprintln!("FAILED {name}\n{how}");
        }
    }
    if passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// Measures one unit: the library, where it has no path, or a program
/// over the base of the library.
fn measured(name: &str, path: Option<&PathBuf>, measure: &Measure) -> Result<(), String> {
    let Some(path) = path else {
        let _ = Base::none(Limits::default()).measure(&runner::base_sources(), measure);
        return Ok(());
    };
    let program = Program::new(name, path)?;
    let sources = program.sources(&Map::default())?;
    let _ = runner::base(Limits::default()).measure(&sources, measure);
    Ok(())
}
