//! The tests of the programs of `tests/` (`tests/CLAUDE.md`): two nets
//! over one check of each program.
//!
//! ```text
//! cargo test -p luminus_cli --test programs -- [net=NAME]... [FILTER]... [OPTION]...
//! ```
//!
//! - `programs`: what the compiler says of each program is what its marks
//!   say, its fixes hold, and it says the same under each tuning of
//!   `runner::tunings`;
//! - `meetings`: a program rewritten so that a part of it passes through
//!   one more feature is answered as it was (`meetings/`).
//!
//! A filter is a part of a path under `tests/`, so it names one program or
//! one folder; with none, every program runs but those `runner::OWED`
//! keeps out, which a run takes where a filter names them. `tunings=all` takes
//! every tuning in the net of programs, as the run that closes a phase
//! does; `tunings=certified` takes, in their place, the one where the
//! replay checks the answers the search's index left.
//! `rewrite=`, `pairs`, `pairs=all`, `brief` and `write-table` are of
//! meetings. The nets of a run are those it names with `net=`, or else
//! those its options are of, or else both. Meetings makes one check of
//! each kind (`meetings::select`), and every check with `pairs=all`.
//!
//! Each program is checked once as written, on every thread, and that one
//! check serves both nets: its report is what the marks are held against
//! and what each tuning and each rewrite must say again. Then the work of
//! the two nets is one queue over the threads, the costliest first by an
//! estimate from the time of that check, so no net waits for another and
//! no piece ends the run alone.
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
//! - each tuning of the run reports what the check as written reports;
//! - each diagnostic names the one section of its rule it was found by.
//!
//! A program `runner::OWED` lists is known to fail as written, at the
//! lines it lists: the net passes where exactly those fail, each at
//! exactly its lines, and one that says more, or less, fails it as a
//! program not listed does. Each is written in a line with its cause,
//! and with what it says at its lines where a filter of the run names
//! it; a tuning that does not say what it says as written fails it as
//! any program.
//!
//! Only the programs that fail are written, each with what was expected
//! and with the whole text of a diagnostic nobody marked. The run holds
//! for each program its report and what each net keeps of it.

mod meetings;
mod runner;

use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

use luminus_cli::{Report, available_threads, in_parallel};
use luminus_rules::Limits;
use luminus_structures::Map;
use runner::{
    Checked, Mark, Program, Taken, Tunings, caught, on_large_stack, programs, real, severity_word,
    tuning_holds, tunings,
};

/// The nets a run takes.
#[derive(Clone, Copy, Default)]
struct Nets {
    programs: bool,
    meetings: bool,
}

impl Nets {
    fn any(self) -> bool {
        self.programs || self.meetings
    }
}

/// What a run asks.
struct Run {
    nets: Nets,
    tunings: Tunings,
    meetings: meetings::Options,
}

/// What the check of one program as written gives the nets.
#[derive(Default)]
struct First {
    /// Why the program could not be read or checked: it fails every net.
    broken: Option<String>,
    /// How it fails the net of programs as written: its marks and its
    /// fixes.
    failed: String,
    /// What it says where it differs from its marks as `runner::OWED`
    /// owes, written where a filter of the run names it.
    owing: String,
    /// The program and the report of its check, which its tunings are
    /// held against.
    kept: Option<(Program, Report)>,
    /// How long its check took, which the estimates of its work read.
    took: Duration,
    met: Option<Result<(meetings::Original, meetings::Outcome), meetings::Outcome>>,
}

/// A piece of the work of a net.
enum Work {
    /// A program, by its place in the run, under a tuning, by its place
    /// in `tunings`.
    Tuning(usize, usize),
    Job(meetings::Job),
}

/// What a piece of the work found.
enum Done {
    /// How a program failed under a tuning, empty where it did not.
    Program(usize, String),
    Meetings(meetings::Outcome),
}

fn main() -> ExitCode {
    let mut arguments: Vec<String> = std::env::args().skip(1).collect();
    let mut named = Nets::default();
    let mut unknown = None;
    arguments.retain(|argument| {
        let Some(net) = argument.strip_prefix("net=") else {
            return true;
        };
        match net {
            "programs" => named.programs = true,
            "meetings" => named.meetings = true,
            _ => unknown = Some(argument.clone()),
        }
        false
    });
    let taken = Tunings::take(&mut arguments);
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
    let asked = Nets {
        programs: taken != Tunings::Commit,
        meetings: meetings.asked(),
    };
    let nets = [named, asked]
        .into_iter()
        .find(|nets| nets.any())
        .unwrap_or(Nets {
            programs: true,
            meetings: true,
        });
    if nets.meetings
        && let Err(how) = meetings.settle(&filters)
    {
        eprintln!("{how}");
        return ExitCode::FAILURE;
    }
    let mut programs = programs(&filters);
    // A line of `OWED` no program has, which a run of every program finds.
    let unknown_owed: Vec<&str> = runner::OWED
        .iter()
        .map(|(name, _, _)| *name)
        .filter(|owed| filters.is_empty() && !programs.iter().any(|(name, _)| name == owed))
        .collect();
    programs.retain(|(name, _)| !runner::kept_out(name, &filters));
    if programs.is_empty() {
        eprintln!("no program under tests/ matches");
        return ExitCode::FAILURE;
    }
    let run = Run {
        nets,
        tunings: taken,
        meetings,
    };

    // A panic is written with its program, not when it happens.
    std::panic::set_hook(Box::new(|_| {}));
    let firsts = in_parallel(&programs, available_threads(), |(name, path)| {
        on_large_stack(|| {
            let mut first = First::default();
            let start = Instant::now();
            let read = caught(|| read(name, path, &run, &mut first));
            // The check as written, its fixes and their tunings.
            runner::COSTS.took(start.elapsed(), format!("{name}, as written"));
            let read =
                read.unwrap_or_else(|message| Err(format!("  the compiler panicked: {message}\n")));
            if let Err(how) = read {
                first.broken = Some(how);
            }
            first
        })
    });

    let mut work: Vec<(Work, Duration)> = Vec::new();
    let mut failed: Vec<String> = Vec::new();
    let mut owed_said: Vec<String> = Vec::new();
    let mut tuned_failed: Vec<String> = Vec::new();
    let mut broken: Vec<bool> = Vec::new();
    let mut kept = Vec::new();
    let mut read = Vec::new();
    for (index, ((name, _), first)) in programs.iter().zip(firsts).enumerate() {
        if let Some(how) = &first.broken {
            eprintln!("FAILED {name}\n{how}");
        }
        broken.push(first.broken.is_some());
        failed.push(first.failed);
        owed_said.push(first.owing);
        tuned_failed.push(String::new());
        if let Some((program, _)) = &first.kept {
            for (tuning, (limits, _)) in tunings(run.tunings, &program.name).iter().enumerate() {
                // A collection at every turn costs two or three times
                // the check on most programs and thirty on the costliest,
                // which the weight puts first; another tuning, about the
                // check.
                let times = if limits.tuning.collection.during == 0 {
                    7
                } else {
                    1
                };
                work.push((Work::Tuning(index, tuning), first.took * times));
            }
        }
        kept.push(first.kept);
        read.extend(first.met);
    }
    let (originals, jobs, mut total, made) = meetings::jobs(read, &run.meetings);
    for (job, cost) in jobs {
        work.push((Work::Job(job), cost));
    }
    work.sort_by_key(|(_, cost)| std::cmp::Reverse(*cost));

    let done = in_parallel(&work, available_threads(), |(work, _)| {
        let start = Instant::now();
        let (done, named) = match work {
            Work::Tuning(index, tuning) => {
                let (program, report) = kept[*index].as_ref().expect("a program tuned is kept");
                let (_, said) = tunings(run.tunings, &program.name)[*tuning];
                let how = tuned(program, report, run.tunings, *tuning);
                (
                    Done::Program(*index, how),
                    format!("{}, {said}", program.name),
                )
            }
            Work::Job(job) => (
                Done::Meetings(meetings::job(&originals, job, &run.meetings)),
                job.named(&originals, &run.meetings),
            ),
        };
        runner::COSTS.took(start.elapsed(), named);
        done
    });
    for done in done {
        match done {
            Done::Program(index, how) => tuned_failed[index].push_str(&how),
            Done::Meetings(outcome) => total.join(outcome),
        }
    }

    let twice = runner::COSTS.write();
    for failure in &twice {
        eprintln!("{failure}");
    }
    let mut passed = !broken.contains(&true) && twice.is_empty();
    let checked = programs
        .iter()
        .filter(|(name, _)| !name.starts_with("syntax/") && !runner::beside(name))
        .count();
    if run.nets.programs {
        let mut count = 0;
        let mut owing = 0;
        for (index, (name, _)) in programs.iter().enumerate() {
            if broken[index] {
                continue;
            }
            let (written, tuned) = (&failed[index], &tuned_failed[index]);
            let how = match runner::owed(name) {
                Some((Taken::Failing(_), cause)) if written.is_empty() => {
                    owing += 1;
                    eprintln!("OWED {name}: {cause}");
                    if !filters.is_empty() {
                        eprintln!("{}", owed_said[index]);
                    }
                    tuned.clone()
                }
                Some((Taken::KeptOut, cause)) if !written.is_empty() => {
                    owing += 1;
                    eprintln!("OWED {name}: {cause}");
                    if !filters.is_empty() {
                        eprintln!("{written}");
                    }
                    tuned.clone()
                }
                Some((Taken::KeptOut, _)) => format!(
                    "  passes, and `runner::OWED` lists it as failing: take it off the list\n{tuned}"
                ),
                Some((Taken::Failing(_), _)) | None => format!("{written}{tuned}"),
            };
            if !how.is_empty() {
                count += 1;
                eprintln!("FAILED {name}\n{how}");
            }
        }
        for name in &unknown_owed {
            count += 1;
            eprintln!("FAILED {name}\n  `runner::OWED` lists it, and no program is at that path\n");
        }
        eprintln!(
            "programs: {} programs, {count} failed, {owing} owed",
            programs.len()
        );
        passed &= count == 0;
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
            (first.failed, first.owing) = written(&program, &checked, run.tunings)?;
        }
        return Ok(());
    }
    let sources = program.sources(&Map::default())?;
    let start = Instant::now();
    let report = runner::check_over(&program, Limits::default(), &sources);
    first.took = start.elapsed();
    let checked = Checked {
        program: &program,
        sources,
        report,
    };
    if run.nets.programs {
        (first.failed, first.owing) = written(&program, &checked, run.tunings)?;
    }
    // The library and the examples are checked by the net of programs
    // alone: a rewrite checks its whole program again at each place, and
    // a file of the library is a module that many programs of `tests/`
    // write for one feature each.
    if run.nets.meetings && !runner::beside(name) {
        first.met = Some(meetings::Original::read(
            name,
            path,
            &checked,
            first.took,
            &run.meetings,
        ));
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
/// reports against its marks, but at the lines `runner::OWED` owes of it,
/// and its fixes; and what it says at those lines.
fn written(
    program: &Program,
    checked: &Checked<'_>,
    tunings: Tunings,
) -> Result<(String, String), String> {
    let mut marks = Vec::new();
    for file in &program.files {
        let text = runner::read_text(file)?;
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
    // Each line owed is taken from what differs, and is a failure where
    // the program does not differ there as owed.
    let mut owing = String::new();
    let owed = match runner::owed(&program.name) {
        Some((Taken::Failing(owed), _)) => owed,
        Some((Taken::KeptOut, _)) | None => &[],
    };
    for &differs in owed {
        let (said, at) = differs.at()?;
        let (file, line, code) = &at;
        let file = file.file_name().unwrap_or_default().to_string_lossy();
        if said && let Some(index) = unmarked.iter().position(|d| checked.expected(d) == at) {
            checked.write(unmarked.remove(index), &mut owing);
        } else if !said && let Some(index) = marks.iter().position(|mark| mark.at == at) {
            marks.remove(index);
            writeln!(
                owing,
                "  {file}, line {line}: marked {code}, and it is not reported"
            )
            .unwrap();
        } else {
            let owes = match said {
                true => "said and not marked",
                false => "marked and not said",
            };
            writeln!(
                how,
                "  {file}, line {line}: `runner::OWED` owes {code} {owes}, and it is not: \
                 take the line off the list"
            )
            .unwrap();
        }
    }
    for Mark {
        at: (file, line, code),
        ..
    } in marks
    {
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
    // A diagnostic names the one section whose rule the program broke at
    // its place (`language/errors.md`): its maker names it where its code
    // has several (`Diagnostic::found_by`).
    for diagnostic in checked.report.diagnostics() {
        if diagnostic.rules().len() > 1 {
            how.push_str(
                "  reported with every section of its code, not the one it was found by:\n",
            );
            checked.write(diagnostic, &mut how);
        }
    }
    fixes_hold(program, checked, tunings, &mut how)?;
    Ok((how, owing))
}

/// Applies one round of the fixes of a program and checks it again, as
/// `luminus check --fix` does (`luminus_cli::round`). What the new check
/// reports may be what was not fixed, where the round moved it to, and a
/// new diagnostic that has a fix of its own. Anything else is written to
/// `how`: a fix that left its diagnostic, or a round that brought an
/// error with no fix, which `--fix` would take back.
fn fixes_hold(
    program: &Program,
    before: &Checked<'_>,
    tunings: Tunings,
    how: &mut String,
) -> Result<(), String> {
    let checked = |texts: &Map<PathBuf, String>| {
        let Checked {
            sources, report, ..
        } = Checked::new(program, texts, tunings)?;
        Ok::<_, String>(luminus_cli::Checked { sources, report })
    };
    let texts = Map::default();
    let Some(round) = luminus_cli::round(&before.sources, &before.report, &texts, checked)? else {
        return Ok(());
    };
    let diagnostics = round.after.report.diagnostics();
    for index in round.judged.left {
        how.push_str("  its fix leaves it where it was:\n");
        runner::write(&round.after.sources, &diagnostics[index], how);
    }
    for index in round.judged.brought {
        how.push_str("  the fixes bring an error that has no fix:\n");
        runner::write(&round.after.sources, &diagnostics[index], how);
    }
    Ok(())
}
