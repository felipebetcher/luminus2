//! The tests of the programs of `tests/` (`tests/CLAUDE.md`): three nets
//! over one check of each program.
//!
//! ```text
//! cargo test -p luminus_cli --test programs -- [net=NAME]... [FILTER]... [OPTION]...
//! ```
//!
//! - `programs`: what the compiler says of each program is what its marks
//!   say, its fixes hold, and it says the same under each tuning of
//!   `runner::tunings`;
//! - `oracle`: the kernel refuses on its own each block admitted with one
//!   change that makes it wrong (`oracle/`);
//! - `meetings`: a program rewritten so that a part of it passes through
//!   one more feature is answered as it was (`meetings/`);
//! - `measure`: the elaborator's core measured against today's on the
//!   library and on each program, each definition once (`measure/`). It
//!   runs alone, and takes `measure=`, `seeds=` and `definition=`;
//! - `core`: what the elaborator's core says of each program, with no run
//!   of today's elaborator or kernel, against its marks, and the count of
//!   the programs that pass by folder (`elaboration/`). It runs alone, and
//!   takes `library=fresh`, `definition=`, `seeds=` and `lines=`.
//!
//! A filter is a part of a path under `tests/`, so it names one program or
//! one folder; with none, every program runs. `tunings=all` takes every
//! tuning, in the nets of programs and of the oracle, and every mutant,
//! as the run that closes a phase does. `operator=` is of the oracle;
//! `rewrite=`, `pairs`, `pairs=all`, `brief` and `write-table` are of
//! meetings. The nets of a run are those it names with `net=`, or else
//! those its options are of, or else all three. The oracle and meetings
//! make one check of each kind (`oracle::select`, `meetings::select`),
//! and every check with `tunings=all` and `pairs=all`.
//!
//! Each program is checked once as written, on every thread, by a kernel
//! that keeps what it admits, and that one check serves the three nets:
//! its report is what the marks are held against and what each tuning
//! and each rewrite must say again, and its blocks are what the oracle
//! mutates. Then the work of the three nets is one queue over the
//! threads, the costliest first by an estimate from the time of that
//! check, so no net waits for another and no piece ends the run alone.
//! An estimate orders the work and changes no answer.
//!
//! A program under `syntax/` is read and not checked further; any other
//! is checked in full. What the net of programs checks of a program:
//!
//! - what the compiler reports is exactly what the marks say, by file,
//!   line, code and whether it is an error or a warning, counted: a
//!   program with no mark is accepted with nothing reported;
//! - where a diagnostic has a fix, a round of fixes is applied and the
//!   program checked again, and the fix holds as `luminus check --fix`
//!   asks (`language/errors.md`, Fixes): what was fixed is gone, and the
//!   round brings no error that has no fix;
//! - each tuning of the run reports what the check as written reports.
//!
//! Only the programs that fail are written, each with what was expected
//! and with the whole text of a diagnostic nobody marked. The run holds
//! for each program its report and what each net keeps of it.

mod elaboration;
mod measure;
mod meetings;
mod oracle;
mod runner;

use std::fmt::Write;
use std::path::Path;
use std::process::ExitCode;
use std::time::{Duration, Instant};

use luminus_cli::{Report, available_threads, check_with, in_parallel};
use luminus_diagnostics::{Diagnostic, FixRound, Location, Sources as _};
use luminus_kernel::Limits;
use luminus_structures::Map;
use runner::{
    Checked, Mark, Program, Tunings, caught, on_large_stack, programs, real, severity_word,
    tuning_holds, tunings,
};

/// The nets a run takes.
#[derive(Clone, Copy, Default)]
struct Nets {
    programs: bool,
    oracle: bool,
    meetings: bool,
}

impl Nets {
    fn any(self) -> bool {
        self.programs || self.oracle || self.meetings
    }
}

/// What a run asks.
struct Run {
    nets: Nets,
    tunings: Tunings,
    oracle: oracle::Options,
    meetings: meetings::Options,
}

/// What the check of one program as written gives the nets.
#[derive(Default)]
struct First {
    /// Why the program could not be read or checked: it fails every net.
    broken: Option<String>,
    /// How it fails the net of programs so far.
    failed: String,
    /// The program and the report of its check, which its tunings are
    /// held against.
    kept: Option<(Program, Report)>,
    /// How long its check took, which the estimates of its work read.
    took: Duration,
    units: Vec<oracle::Unit>,
    met: Option<Result<(meetings::Original, meetings::Outcome), meetings::Outcome>>,
}

/// A piece of the work of a net.
enum Work {
    /// A program, by its place in the run, under a tuning, by its place
    /// in `tunings`.
    Tuning(usize, usize),
    Piece(oracle::Piece),
    Job(meetings::Job),
}

/// What a piece of the work found.
enum Done {
    /// How a program failed under a tuning, empty where it did not.
    Program(usize, String),
    Oracle(oracle::Found),
    Meetings(meetings::Outcome),
}

fn main() -> ExitCode {
    let mut arguments: Vec<String> = std::env::args().skip(1).collect();
    let mut named = Nets::default();
    let mut measured = false;
    let mut core = false;
    let mut unknown = None;
    arguments.retain(|argument| {
        let Some(net) = argument.strip_prefix("net=") else {
            return true;
        };
        match net {
            "programs" => named.programs = true,
            "oracle" => named.oracle = true,
            "meetings" => named.meetings = true,
            "measure" => measured = true,
            "core" => core = true,
            _ => unknown = Some(argument.clone()),
        }
        false
    });
    let core_options = match core.then(|| elaboration::Options::take(&mut arguments)) {
        Some(Err(wrong)) => {
            eprintln!("{wrong}");
            return ExitCode::from(2);
        }
        taken => taken.and_then(Result::ok).unwrap_or_default(),
    };
    let measure = match measure::take(&mut arguments) {
        Ok(measure) => measure,
        Err(wrong) => {
            eprintln!("{wrong}");
            return ExitCode::from(2);
        }
    };
    let taken = Tunings::take(&mut arguments);
    let oracle = oracle::Options::take(&mut arguments, taken);
    let mut meetings = meetings::Options::take(&mut arguments);
    let unknown = unknown.or_else(|| {
        arguments
            .iter()
            .find(|argument| argument.starts_with('-') || argument.contains('='))
            .cloned()
    });
    if let Some(option) = unknown {
        eprintln!("unknown option `{option}`: the top of `tests/programs.rs` lists them");
        return ExitCode::from(2);
    }
    let filters = arguments;
    if core {
        if measured || named.any() || measure.is_some() {
            eprintln!("the net `core` runs alone");
            return ExitCode::from(2);
        }
        return elaboration::run(&filters, &core_options);
    }
    if measured || measure.is_some() {
        return match measure {
            Some(measure) if measured && !named.any() => measure::run(&filters, &measure),
            Some(_) if measured => {
                eprintln!("the net `measure` runs alone");
                ExitCode::from(2)
            }
            _ => {
                eprintln!("`net=measure` and `measure=FILE` go together");
                ExitCode::from(2)
            }
        };
    }
    let asked = Nets {
        programs: taken == Tunings::All,
        oracle: taken == Tunings::All || oracle.asked(),
        meetings: meetings.asked(),
    };
    let nets = [named, asked]
        .into_iter()
        .find(|nets| nets.any())
        .unwrap_or(Nets {
            programs: true,
            oracle: true,
            meetings: true,
        });
    if nets.meetings
        && let Err(how) = meetings.settle(&filters)
    {
        eprintln!("{how}");
        return ExitCode::FAILURE;
    }
    let oracle_whole = filters.is_empty() && !oracle.asked();
    let programs = programs(&filters);
    if programs.is_empty() {
        eprintln!("no program under tests/ matches");
        return ExitCode::FAILURE;
    }
    let run = Run {
        nets,
        tunings: taken,
        oracle,
        meetings,
    };

    // A panic is written with its program, not when it happens.
    std::panic::set_hook(Box::new(|_| {}));
    let firsts = in_parallel(&programs, available_threads(), |(name, path)| {
        on_large_stack(|| {
            let mut first = First::default();
            let read = caught(|| read(name, path, &run, &mut first))
                .unwrap_or_else(|message| Err(format!("  the compiler panicked: {message}\n")));
            if let Err(how) = read {
                first.broken = Some(how);
            }
            first
        })
    });

    let mut work: Vec<(Work, Duration)> = Vec::new();
    let mut failed: Vec<String> = Vec::new();
    let mut kept = Vec::new();
    let mut units = Vec::new();
    let mut read = Vec::new();
    let mut broken = 0;
    for (index, ((name, _), first)) in programs.iter().zip(firsts).enumerate() {
        if let Some(how) = &first.broken {
            broken += 1;
            eprintln!("FAILED {name}\n{how}");
        }
        failed.push(first.failed);
        if let Some((program, _)) = &first.kept {
            for (tuning, (limits, _)) in tunings(run.tunings, &program.name).iter().enumerate() {
                // A collection at every turn costs about seven times the
                // check; another tuning, about the check.
                let times = if limits.tuning.collection.during == 0 {
                    7
                } else {
                    1
                };
                work.push((Work::Tuning(index, tuning), first.took * times));
            }
        }
        kept.push(first.kept);
        units.extend(first.units);
        read.extend(first.met);
    }
    let mutants = oracle::select(&mut units);
    for (piece, cost) in oracle::pieces(&units) {
        work.push((Work::Piece(piece), cost));
    }
    let (originals, jobs, mut total, made) = meetings::jobs(read, &run.meetings);
    for (job, cost) in jobs {
        work.push((Work::Job(job), cost));
    }
    work.sort_by_key(|(_, cost)| std::cmp::Reverse(*cost));

    let done = in_parallel(&work, available_threads(), |(work, _)| match work {
        Work::Tuning(index, tuning) => {
            let (program, report) = kept[*index].as_ref().expect("a program tuned is kept");
            Done::Program(*index, tuned(program, report, run.tunings, *tuning))
        }
        Work::Piece(piece) => Done::Oracle(oracle::piece(&units, piece, &run.oracle)),
        Work::Job(job) => Done::Meetings(meetings::job(&originals, job, &run.meetings)),
    });
    let mut found = oracle::Found::default();
    for done in done {
        match done {
            Done::Program(index, how) => failed[index].push_str(&how),
            Done::Oracle(more) => found.join(more),
            Done::Meetings(outcome) => total.join(outcome),
        }
    }

    let mut passed = broken == 0;
    let checked = programs
        .iter()
        .filter(|(name, _)| !name.starts_with("syntax/"))
        .count();
    if run.nets.programs {
        let mut count = 0;
        for ((name, _), how) in programs.iter().zip(&failed) {
            if !how.is_empty() {
                count += 1;
                eprintln!("FAILED {name}\n{how}");
            }
        }
        eprintln!("programs: {} programs, {count} failed", programs.len());
        passed &= count == 0;
    }
    if run.nets.oracle {
        passed &= oracle::finish(found, checked, units.len(), mutants, oracle_whole);
    }
    if run.nets.meetings {
        passed &= meetings::finish(total, checked, made, &run.meetings);
    }
    if passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// Checks one program as written, and gives each net of the run what it
/// keeps of that check.
fn read(name: &str, path: &Path, run: &Run, first: &mut First) -> Result<(), String> {
    let program = Program::new(name, path)?;
    if name.starts_with("syntax/") {
        if run.nets.programs {
            let checked = Checked::once(&program, &Map::default())?;
            first.failed = written(&program, &checked, run.tunings)?;
        }
        return Ok(());
    }
    let sources = program.sources(&Map::default())?;
    let base = runner::base(Limits::default());
    let mut kernel = base.kernel();
    let poison = run.nets.oracle.then(|| oracle::poison(&mut kernel));
    let start = Instant::now();
    let report = check_with(&sources, &kernel, &base);
    first.took = start.elapsed();
    let checked = Checked {
        program: &program,
        sources,
        report,
    };
    if run.nets.programs {
        first.failed = written(&program, &checked, run.tunings)?;
    }
    if run.nets.meetings {
        first.met = Some(meetings::Original::read(
            name,
            path,
            &checked,
            first.took,
            &run.meetings,
        ));
    }
    if let Some(poison) = poison {
        first.units = oracle::units(name, kernel, &poison, &run.oracle);
    }
    if run.nets.programs {
        first.kept = Some((program.clone(), checked.report));
    }
    Ok(())
}

/// Checks a program under one tuning against the report of its check as
/// written, and says how it failed, or nothing.
fn tuned(program: &Program, report: &Report, run: Tunings, tuning: usize) -> String {
    let (limits, said) = tunings(run, &program.name)[tuning];
    let holds = caught(|| {
        let sources = program.sources(&Map::default())?;
        tuning_holds(program, &sources, report, limits, said)
    })
    .unwrap_or_else(|message| Err(format!("  the compiler panicked {said}: {message}\n")));
    holds.err().unwrap_or_default()
}

/// What the net of programs finds of a program as written: what its check
/// reports against its marks, and its fixes.
fn written(program: &Program, checked: &Checked<'_>, tunings: Tunings) -> Result<String, String> {
    let (mut how, _) = against_marks(program, checked)?;
    fixes_hold(program, checked, tunings, &mut how)?;
    Ok(how)
}

/// What a check reports against the marks of its program: how it fails
/// them, written, and the kind of each way it does, as `reported LUS2001`,
/// `marked LUS2001` or `data of LUS2001`.
fn against_marks(
    program: &Program,
    checked: &Checked<'_>,
) -> Result<(String, Vec<String>), String> {
    let mut kinds = Vec::new();
    let mut marks = Vec::new();
    for file in &program.files {
        let text = std::fs::read_to_string(file).map_err(|error| format!("  {error}\n"))?;
        marks.extend(runner::marks(&real(file), &text)?);
    }
    let mut how = String::new();
    marks.sort_by(|one, other| one.at.cmp(&other.at));
    let mut unmarked = Vec::new();
    for diagnostic in checked.report.diagnostics() {
        let at = checked.expected(diagnostic);
        let first = marks.partition_point(|mark| mark.at < at);
        let same = first + marks[first..].partition_point(|mark| mark.at == at);
        match marks[first..same]
            .iter()
            .position(|mark| mark.holds(diagnostic))
        {
            Some(index) => {
                marks.remove(first + index);
            }
            None if first < same => {
                kinds.push(format!("data of {}", diagnostic.code));
                let mark = marks.remove(first);
                for (name, text) in &mark.data {
                    let said = diagnostic.message.value(name).map(|value| value.written());
                    if said.as_ref() == Some(text) {
                        continue;
                    }
                    let said =
                        said.map_or_else(|| "nothing".to_owned(), |said| format!("\"{said}\""));
                    writeln!(how, "  {name}: marked \"{text}\", and its data says {said}").unwrap();
                }
                checked.write(diagnostic, &mut how);
            }
            None => unmarked.push(diagnostic),
        }
    }
    for Mark {
        at: (file, line, code),
        ..
    } in marks
    {
        kinds.push(format!("marked {code}"));
        let word = severity_word(code.severity());
        let file = file.file_name().unwrap_or_default().to_string_lossy();
        writeln!(
            how,
            "  {file}, line {line}: marked {word} {code}, and it is not reported"
        )
        .unwrap();
    }
    for diagnostic in unmarked {
        kinds.push(format!("reported {}", diagnostic.code));
        how.push_str("  reported and not marked:\n");
        checked.write(diagnostic, &mut how);
    }
    Ok((how, kinds))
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
    let mut texts = Map::default();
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
