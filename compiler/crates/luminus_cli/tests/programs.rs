//! The tests of the programs of `tests/` (`tests/CLAUDE.md`): two nets
//! over one check of each program.
//!
//! ```text
//! cargo test -p luminus_cli --test programs -- [net=NAME]... [FILTER]... [except=PART]... [OPTION]...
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
//! keeps out, which a run takes where a filter names them. `except=PART`
//! leaves out each program whose path holds `PART`.
//! `tunings=none` and `tunings=all` are of the net of programs
//! (`runner::Tunings`): none is the quick run, each program as written
//! and nothing else; all is every tuning on every program and on the
//! library, as the run that closes a phase takes it. Neither is the
//! whole run of a task, before its commits land (`tests/CLAUDE.md`,
//! Running, says which run is made when).
//! `twice` checks each program a second time, on one thread over a base
//! of its own, and fails it where the two checks part in their reports
//! or in the bytes of a block (`runner::twice`); the run then serves one
//! program at a time, so that each check as written has every thread.
//! `rewrite=`, `pairs`, `pairs=all`, `brief` and `write-table` are of
//! meetings. The nets of a run are those it names with `net=`, or else
//! those its options are of, or else both. Meetings makes one check of
//! each kind (`meetings::select`), and every check with `pairs=all`.
//!
//! Each program is checked once as written, and that one check serves
//! both nets: its report is what the marks are held against and what
//! each tuning and each rewrite must say again. The work of the run is
//! one queue over the threads (`Shared::serve`), as cargo's queue of
//! jobs: every check as written first, then the costliest piece ready,
//! by an estimate from the time of the program's check as written. A
//! program's tunings are ready when its check as written ends, and the
//! meetings when the last one ends, since they are chosen over every
//! program; so no net waits for another, no thread waits for a phase to
//! end, and no piece ends the run alone. An estimate orders the work and
//! changes no answer.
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
//! - each diagnostic names the one section of its rule it was found by;
//! - a program marked to run prints what its marks say and exits with its
//!   status (`runner::ran`).
//!
//! A program `runner::OWED` lists is known to fail as written, at the
//! lines it lists: the net passes where exactly those fail, each at
//! exactly its lines, and one that says more, or less, fails it as a
//! program not listed does. Each is written in a line with its cause,
//! and with what it says at its lines where a filter of the run names
//! it; a tuning that does not say what it says as written fails it as
//! any program.
//!
//! A piece of work that runs past the bound of its kind of run (`hung`)
//! fails the run at once, with the name of each piece still running
//! (`Shared::watch`).
//!
//! Only the programs that fail are written, each with what was expected
//! and with the whole text of a diagnostic nobody marked. The run holds
//! for each program its report and what each net keeps of it.

mod meetings;
mod runner;

use std::cmp::Ordering;
use std::collections::BinaryHeap;
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::{Condvar, LazyLock, Mutex, OnceLock};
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
    /// Whether each program is checked twice (`runner::twice`).
    twice: bool,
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

/// A piece of the work of a run.
enum Work {
    /// A program, by its place in the run, checked as written.
    Written(usize),
    /// A program under a tuning, by its place in `tunings`.
    Tuning(usize, usize),
    Job(meetings::Job),
}

/// What a piece of the work found.
enum Done {
    /// How a program failed under a tuning, empty where it did not.
    Program(usize, String),
    Meetings(meetings::Outcome),
    /// A piece of work that panicked outside the check it runs, which
    /// fails the run.
    Panicked(String),
}

/// A piece of work ready to be taken, with the estimate of its cost:
/// the costliest is taken first, and of equal estimates the first made
/// ready.
struct Ready {
    cost: Duration,
    order: usize,
    work: Work,
}

impl PartialEq for Ready {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for Ready {}

impl PartialOrd for Ready {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Ready {
    fn cmp(&self, other: &Self) -> Ordering {
        self.cost
            .cmp(&other.cost)
            .then(other.order.cmp(&self.order))
    }
}

/// The work of a run as its threads share it: what is ready, what is
/// taken and not ended, and what each piece ended with.
struct Queue {
    ready: BinaryHeap<Ready>,
    /// How many pieces were made ready, which orders those of one
    /// estimate.
    made_ready: usize,
    /// The pieces taken and not ended: none, with none ready, is the end
    /// of the run, since only a piece that ends makes another ready.
    running: usize,
    /// The pieces taken and not ended, each by the order it was made
    /// ready in, with its name and when it was taken: what the watch of
    /// the run reads (`Shared::watch`).
    taken: Map<usize, (String, Instant)>,
    /// The programs whose check as written has not ended.
    unwritten: usize,
    /// What the check of each program as written gave, once it ended.
    firsts: Vec<Option<First>>,
    /// The checks of meetings, once every program is checked as
    /// written: what the checks made of the programs read, and how many
    /// checks of the possible the run makes.
    meetings: Option<(meetings::Outcome, meetings::Made)>,
    done: Vec<Done>,
}

impl Queue {
    fn push(&mut self, work: Work, cost: Duration) {
        self.made_ready += 1;
        self.ready.push(Ready {
            cost,
            order: self.made_ready,
            work,
        });
    }
}

fn main() -> ExitCode {
    let began = *STARTED;
    let mut arguments: Vec<String> = std::env::args().skip(1).collect();
    let mut named = Nets::default();
    let mut unknown = None;
    let mut except = Vec::new();
    arguments.retain(|argument| {
        if let Some(part) = argument.strip_prefix("except=") {
            except.push(part.to_owned());
            return false;
        }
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
    let twice = arguments.len();
    arguments.retain(|argument| argument != "twice");
    let twice = arguments.len() < twice;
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
    let every = filters.is_empty() && except.is_empty();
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
        && let Err(how) = meetings.settle(every)
    {
        eprintln!("{how}");
        return ExitCode::FAILURE;
    }
    let mut programs = programs(&filters, &except);
    // A line of `OWED` no program has, which a run of every program finds.
    let unknown_owed: Vec<&str> = runner::OWED
        .iter()
        .map(|(name, _, _)| *name)
        .filter(|owed| every && !programs.iter().any(|(name, _)| name == owed))
        .collect();
    programs.retain(|(name, _)| !runner::kept_out(name, &filters));
    if programs.is_empty() {
        eprintln!("no program under tests/ matches");
        return ExitCode::FAILURE;
    }
    let run = Run {
        nets,
        tunings: taken,
        twice,
        meetings,
    };

    // A panic is written with its program, not when it happens.
    std::panic::set_hook(Box::new(|_| {}));
    let mut queue = Queue {
        ready: BinaryHeap::new(),
        made_ready: 0,
        running: 0,
        taken: Map::default(),
        unwritten: programs.len(),
        firsts: programs.iter().map(|_| None).collect(),
        meetings: None,
        done: Vec::new(),
    };
    // Every check as written before any other piece: the meetings are
    // chosen once all of them ended.
    for index in 0..programs.len() {
        queue.push(Work::Written(index), Duration::MAX);
    }
    let shared = Shared {
        programs: &programs,
        run: &run,
        queue: Mutex::new(queue),
        woken: Condvar::new(),
        kept: programs.iter().map(|_| OnceLock::new()).collect(),
        originals: OnceLock::new(),
        written: OnceLock::new(),
    };
    let threads = if run.twice { 1 } else { available_threads() };
    std::thread::scope(|scope| {
        scope.spawn(|| shared.watch());
        in_parallel(&vec![(); threads], threads, |()| shared.serve());
    });
    let Shared { queue, written, .. } = shared;
    let queue = queue.into_inner().expect("no piece panics under the lock");
    let written = written.get().copied().unwrap_or_default();
    let (mut total, made) = queue.meetings.expect("the meetings are chosen at the end");
    let mut failed: Vec<String> = Vec::new();
    let mut owed_said: Vec<String> = Vec::new();
    let mut tuned_failed: Vec<String> = programs.iter().map(|_| String::new()).collect();
    let mut broken: Vec<bool> = Vec::new();
    for ((name, _), first) in programs.iter().zip(queue.firsts) {
        let first = first.expect("every program is checked as written");
        if let Some(how) = &first.broken {
            eprintln!("FAILED {name}\n{how}");
        }
        broken.push(first.broken.is_some());
        failed.push(first.failed);
        owed_said.push(first.owing);
    }
    let mut panicked = false;
    for done in queue.done {
        match done {
            Done::Program(index, how) => tuned_failed[index].push_str(&how),
            Done::Meetings(outcome) => total.join(outcome),
            Done::Panicked(how) => {
                panicked = true;
                eprintln!("{how}");
            }
        }
    }

    let twice = runner::COSTS.write();
    eprintln!(
        "costs: the run took {:.0} s from its start, the checks as written {:.0} s of it",
        began.elapsed().as_secs_f64(),
        written.as_secs_f64()
    );
    for failure in &twice {
        eprintln!("{failure}");
    }
    if run.twice {
        eprint!("{}", runner::twice::said());
    }
    let mut passed = !broken.contains(&true) && twice.is_empty() && !panicked;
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

/// What the threads of a run share.
struct Shared<'run> {
    programs: &'run [(String, PathBuf)],
    run: &'run Run,
    queue: Mutex<Queue>,
    /// Rung where a piece ends: it may have made others ready, or ended
    /// the run.
    woken: Condvar,
    /// The program and the report of its check as written, which its
    /// tunings are held against, by its place in the run, once checked.
    kept: Vec<OnceLock<(Program, Report)>>,
    /// The programs the meetings rewrite, once every program is checked
    /// as written.
    originals: OnceLock<Vec<meetings::Original>>,
    /// When the last check as written ended, from the start of the run.
    written: OnceLock<Duration>,
}

impl Shared<'_> {
    /// Takes the costliest piece ready and runs it, until no piece is
    /// ready or taken. A thread with nothing ready waits for a piece to
    /// end. O(log of the pieces ready) for each piece, under the lock.
    fn serve(&self) {
        loop {
            let taken = {
                let mut queue = self.queue.lock().expect("no piece panics under the lock");
                loop {
                    if let Some(ready) = queue.ready.pop() {
                        queue.running += 1;
                        let named = self.named(&ready.work);
                        queue
                            .taken
                            .insert(ready.order, (named.clone(), Instant::now()));
                        break Some((ready.order, ready.work, named));
                    }
                    if queue.running == 0 {
                        break None;
                    }
                    queue = self
                        .woken
                        .wait(queue)
                        .expect("no piece panics under the lock");
                }
            };
            let Some((order, work, named)) = taken else {
                self.woken.notify_all();
                return;
            };
            let done = caught(|| self.work(&work, named)).unwrap_or_else(|message| {
                Some(Done::Panicked(format!(
                    "FAILED the run\n  a piece of its work panicked: {message}\n"
                )))
            });
            let mut queue = self.queue.lock().expect("no piece panics under the lock");
            queue.running -= 1;
            queue.taken.remove(&order);
            queue.done.extend(done);
            if let Work::Written(index) = work {
                self.written_ended(&mut queue, index);
            }
            drop(queue);
            self.woken.notify_all();
        }
    }

    /// Watches the pieces taken, until the run ends: one taken longer
    /// than `hung` allows is held by a loop that the budgets of the check
    /// do not end in time, which would hold the run without end. The run
    /// then writes each piece that has not ended with how long it ran,
    /// and fails at once, since a thread cannot be stopped from outside.
    /// It wakes when a piece ends and when the oldest piece would pass the
    /// bound, so it costs a look at the pieces taken for each piece that ends.
    fn watch(&self) {
        let bound = hung(self.run.tunings);
        let mut queue = self.queue.lock().expect("no piece panics under the lock");
        loop {
            if queue.ready.is_empty() && queue.running == 0 {
                return;
            }
            let oldest = queue.taken.values().map(|(_, since)| *since).min();
            let left = oldest.map_or(bound, |since| bound.saturating_sub(since.elapsed()));
            if left.is_zero() {
                let mut said = String::from("FAILED the run\n");
                for (named, since) in queue.taken.values() {
                    let ran = since.elapsed().as_secs();
                    let _ = writeln!(said, "  {named}: running for {ran} s");
                }
                let _ = writeln!(
                    said,
                    "  a piece past {} s has not ended within the budgets of the check: \
                     the loop that holds it is the finding (`tests/CLAUDE.md`, Running)",
                    bound.as_secs()
                );
                eprint!("{said}");
                std::process::exit(1);
            }
            queue = self
                .woken
                .wait_timeout(queue, left)
                .expect("no piece panics under the lock")
                .0;
        }
    }

    /// The name of a piece of work, as the costs of the run write it.
    fn named(&self, work: &Work) -> String {
        match work {
            Work::Written(index) => format!("{}, as written", self.programs[*index].0),
            Work::Tuning(index, tuning) => {
                let name = &self.programs[*index].0;
                let (_, said) = tunings(self.run.tunings, name)[*tuning];
                format!("{name}, {said}")
            }
            Work::Job(job) => {
                let originals = self
                    .originals
                    .get()
                    .expect("a job is made with its originals");
                job.named(originals, &self.run.meetings)
            }
        }
    }

    /// Runs a piece of work, and gives what it found; a check as written
    /// keeps what it gives in `Queue::firsts`, where it ends.
    fn work(&self, work: &Work, named: String) -> Option<Done> {
        let start = Instant::now();
        let run = self.run;
        let (done, kind) = match work {
            Work::Written(index) => {
                let (name, path) = &self.programs[*index];
                let first = on_large_stack(|| {
                    let mut first = First::default();
                    let read = caught(|| read(name, path, run, &mut first));
                    let read = read.unwrap_or_else(|message| {
                        Err(format!("  the compiler panicked: {message}\n"))
                    });
                    if let Err(how) = read {
                        first.broken = Some(how);
                    }
                    first
                });
                let mut queue = self.queue.lock().expect("no piece panics under the lock");
                queue.firsts[*index] = Some(first);
                drop(queue);
                // The check as written, its fixes and their tunings.
                (None, "as written")
            }
            Work::Tuning(index, tuning) => {
                let (program, report) = self.kept[*index].get().expect("a program tuned is kept");
                let (_, said) = tunings(run.tunings, &program.name)[*tuning];
                let how = tuned(program, report, run.tunings, *tuning);
                (Some(Done::Program(*index, how)), said)
            }
            Work::Job(job) => {
                let originals = self
                    .originals
                    .get()
                    .expect("a job is made with its originals");
                (
                    Some(Done::Meetings(meetings::job(originals, job, &run.meetings))),
                    "meetings",
                )
            }
        };
        runner::COSTS.took(start.elapsed(), kind, named);
        done
    }

    /// Makes ready what the check of a program as written lets run: its
    /// tunings, and once every program is checked, the meetings.
    fn written_ended(&self, queue: &mut Queue, index: usize) {
        let first = queue.firsts[index].get_or_insert_with(|| First {
            broken: Some("  the run panicked around its check as written\n".to_owned()),
            ..First::default()
        });
        let took = first.took;
        if let Some((program, report)) = first.kept.take() {
            let tuned = tunings(self.run.tunings, &program.name);
            self.kept[index].get_or_init(|| (program, report));
            for (tuning, (limits, _)) in tuned.iter().enumerate() {
                // A collection at every turn costs two or three times
                // the check on most programs and thirty on the costliest,
                // which the weight puts first; nothing kept read again,
                // about five times, since what the walk keeps is found
                // again at each step; another tuning, about the check.
                let times = if limits.tuning.collection.during == 0 {
                    7
                } else if !limits.tuning.shortcuts.kept {
                    5
                } else {
                    1
                };
                queue.push(Work::Tuning(index, tuning), took * times);
            }
        }
        queue.unwritten -= 1;
        if queue.unwritten > 0 {
            return;
        }
        let _ = self.written.set(STARTED.elapsed());
        let read: Vec<_> = queue
            .firsts
            .iter_mut()
            .filter_map(|first| first.as_mut().and_then(|first| first.met.take()))
            .collect();
        let (originals, jobs, total, made) = meetings::jobs(read, &self.run.meetings);
        let _ = self.originals.set(originals);
        for (job, cost) in jobs {
            queue.push(Work::Job(job), cost);
        }
        queue.meetings = Some((total, made));
    }
}

/// How long a piece of work may run, in a run of these tunings, before
/// the run takes it as one that does not end: about three times the
/// costliest piece of the whole run under the load of another session,
/// near 75 s (the quick run's is near 30 s), so that a hung piece fails
/// them in a few minutes; ten times the costliest piece of the closing
/// run, about 80 s. A loop of the check that spends a step of its budgets ends
/// there, with LUS9002 on its program; this bound is the last guard, for
/// a loop that spends none, or whose steps grow dearer as it goes.
fn hung(tunings: Tunings) -> Duration {
    match tunings {
        Tunings::None | Tunings::Commit => Duration::from_secs(200),
        Tunings::All => Duration::from_secs(800),
    }
}

/// When the run started, which the costs it writes read.
static STARTED: LazyLock<Instant> = LazyLock::new(Instant::now);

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
    if run.twice {
        first.failed += &runner::twice::again(&program, &checked.report)?;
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
        tuning_holds(program, &sources, report, (limits, run), said)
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
    how.push_str(&runner::ran::runs_as_marked(checked)?);
    how.push_str(&runner::written::copies_written(checked));
    Ok((how, owing))
}

/// Applies one round of the fixes of a program and checks it again, as
/// `luminus check --fix` does (`luminus_cli::round`). What the new check
/// reports may be what was not fixed, where the round moved it to, and a
/// new diagnostic that has a fix of its own. Anything else is written to
/// `how`: a fix that left its diagnostic, or a round that brought an
/// error with no fix, which `--fix` would take back.
///
/// The program fixed is checked again under the tunings only in the run
/// that closes a phase. It is a program nobody wrote, a few places off
/// one the run tunes, as a rewrite of the meetings is, and the whole run
/// tunes what the programs write.
fn fixes_hold(
    program: &Program,
    before: &Checked<'_>,
    tunings: Tunings,
    how: &mut String,
) -> Result<(), String> {
    let tunings = match tunings {
        Tunings::All => Tunings::All,
        Tunings::None | Tunings::Commit => Tunings::None,
    };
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
