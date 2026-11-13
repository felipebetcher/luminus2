//! The runner of the tests: every `.lus` file under `tests/` is a program,
//! or a file of one, and the marks on its lines say what the compiler
//! must say of it (`tests/CLAUDE.md`).
//!
//! ```text
//! cargo test -p luminus_cli --test programs -- [FILTER]... [tunings=all]
//! ```
//!
//! A filter is a part of a path under `tests/`, so it names one program or
//! one folder; with none, every program runs. `tunings=all` checks each
//! program under every tuning of `runner::tunings`, as the run that closes
//! a phase does.
//!
//! What a program is to a run and how it is checked is `runner`. The
//! programs run on every thread of the machine, each taking the next
//! from a shared counter (`in_parallel`), as lit and compiletest do with
//! processes. The whole run is O(the bytes of the programs chosen) over
//! the threads, and holds the programs being checked and one line for
//! each that failed.
//!
//! A program under `syntax/` is read and not checked further; any other
//! is checked in full.
//!
//! What is checked of a program:
//!
//! - what the compiler reports is exactly what the marks say, by file,
//!   line, code and whether it is an error or a warning, counted: a
//!   program with no mark is accepted with nothing reported;
//! - where a diagnostic has a fix, a round of fixes is applied and the
//!   program checked again, and the fix holds as `luminus check --fix`
//!   asks (`language/errors.md`, Fixes): what was fixed is gone, and the
//!   round brings no error that has no fix.
//!
//! Only the programs that fail are written, each with what was expected
//! and with the whole text of a diagnostic nobody marked.

mod runner;

use std::collections::HashMap;
use std::fmt::Write;
use std::path::Path;
use std::process::ExitCode;

use luminus_cli::{available_threads, in_parallel};
use luminus_diagnostics::{Diagnostic, FixRound, Location, Sources as _};
use runner::{Checked, Program, Tunings, caught, programs, real, severity_word};

fn main() -> ExitCode {
    let mut filters: Vec<String> = std::env::args().skip(1).collect();
    let tunings = Tunings::take(&mut filters);
    if let Some(option) = filters.iter().find(|filter| filter.starts_with('-')) {
        eprintln!("unknown option `{option}`: an argument is a part of the path of a program");
        return ExitCode::from(2);
    }
    let programs = programs(&filters);
    if programs.is_empty() {
        eprintln!("no program under tests/ matches");
        return ExitCode::FAILURE;
    }

    // A panic is written with its program, not when it happens.
    std::panic::set_hook(Box::new(|_| {}));
    let outcomes = in_parallel(&programs, available_threads(), |(name, path)| {
        caught(|| run(name, path, tunings))
            .unwrap_or_else(|message| Err(format!("  the compiler panicked: {message}\n")))
    });

    let mut failed = 0;
    for ((name, _), outcome) in programs.iter().zip(outcomes) {
        if let Err(how) = outcome {
            failed += 1;
            eprintln!("FAILED {name}\n{how}");
        }
    }
    eprintln!("{} programs, {failed} failed", programs.len());
    if failed == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// Runs one program, and says how it failed where it did.
fn run(name: &str, path: &Path, tunings: Tunings) -> Result<(), String> {
    let program = Program::new(name, path)?;
    let mut marks = Vec::new();
    for file in &program.files {
        let text = std::fs::read_to_string(file).map_err(|error| format!("  {error}\n"))?;
        marks.extend(runner::marks(&real(file), &text)?);
    }
    let checked = Checked::new(&program, &HashMap::new(), tunings)?;

    let mut how = String::new();
    marks.sort();
    let mut unmarked = Vec::new();
    for diagnostic in checked.report.diagnostics() {
        match marks.binary_search(&checked.expected(diagnostic)) {
            Ok(index) => {
                marks.remove(index);
            }
            Err(_) => unmarked.push(diagnostic),
        }
    }
    for (file, line, code) in marks {
        let word = severity_word(code.severity());
        let file = file.file_name().unwrap_or_default().to_string_lossy();
        writeln!(
            how,
            "  {file}, line {line}: marked {word} {code}, and it is not reported"
        )
        .unwrap();
    }
    for diagnostic in unmarked {
        how.push_str("  reported and not marked:\n");
        checked.write(diagnostic, &mut how);
    }

    fixes_hold(&program, &checked, tunings, &mut how)?;
    if how.is_empty() { Ok(()) } else { Err(how) }
}

/// Applies one round of the fixes of a program and checks it again. What
/// the new check reports may be what was not fixed, where the round moved
/// it to, and a new diagnostic that has a fix of its own. Anything else is
/// written to `how`: a fix that left its diagnostic, or a round that
/// brought an error with no fix, which `--fix` would take back.
fn fixes_hold(
    program: &Program,
    before: &Checked<'_>,
    tunings: Tunings,
    how: &mut String,
) -> Result<(), String> {
    let diagnostics = before.report.diagnostics();
    let round = FixRound::choose(diagnostics);
    let mut texts = HashMap::new();
    for file in round.files() {
        let source = before.sources.source(file);
        texts.insert(real(Path::new(source.path)), round.apply(file, source.text));
    }
    if texts.is_empty() {
        return Ok(());
    }
    let after = Checked::new(program, &texts, tunings)?;
    let path = |checked: &Checked<'_>, place: Location| {
        real(Path::new(checked.sources.source(place.file).path))
    };
    let moved = |diagnostic: &Diagnostic<Location>| {
        let place = diagnostic.place;
        (
            path(before, place),
            round.moved(place.file, place.start),
            diagnostic.code,
        )
    };
    let (mut fixed, mut kept) = (Vec::new(), Vec::new());
    for (index, diagnostic) in diagnostics.iter().enumerate() {
        if round.fixes(index) {
            fixed.push(moved(diagnostic));
        } else {
            kept.push(moved(diagnostic));
        }
    }
    kept.sort();
    for diagnostic in after.report.diagnostics() {
        let place = diagnostic.place;
        let found = (path(&after, place), place.start, diagnostic.code);
        if let Ok(index) = kept.binary_search(&found) {
            kept.remove(index);
        } else if fixed.contains(&found) {
            how.push_str("  its fix leaves it where it was:\n");
            after.write(diagnostic, how);
        } else if diagnostic.edits.is_empty() {
            how.push_str("  the fixes bring an error that has no fix:\n");
            after.write(diagnostic, how);
        }
    }
    Ok(())
}
