//! What the tests of the programs of `tests/` share: which programs there
//! are, what one is to a run, its marks, and one check of it.
//!
//! A program is one file, or a folder that holds a `main.lus`: a program
//! of several files. The roots of a folder are its folders, each under
//! its own name, or exactly those its `main.lus` lists as `//~ ROOT
//! name=path`; the files that stand in the folder itself are the paths
//! of the run. Every program has the root `std` at `library/`, unless
//! its folder has its own or lists its roots.
//!
//! The compiler is called as a library, in this process: no process is
//! started to check a program and no output is parsed, so a program
//! costs what checking it costs. A program marked to run is built and
//! run as a process of its own (`ran.rs`). A panic of the compiler is caught and is the
//! failure of its program, as in compiletest's executor.

// Each test uses a part of this.
#![allow(dead_code)]

pub(crate) mod ran;
pub(crate) mod twice;
pub(crate) mod written;

use std::fmt::Write;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};

use std::sync::{Arc, LazyLock, Mutex, OnceLock};
use std::time::{Duration, Instant};

use luminus_cli::{Base, Report, Sources, available_threads, check_syntax};
use luminus_diagnostics::{Code, Diagnostic, Location, Severity, Sources as _, write_text};
use luminus_rules::{Collection, Events, Limits, Replayed, Shortcuts, Stacks, Tuning, Woken};
use luminus_structures::Map;
use luminus_target::Target;

/// The folder of the programs.
pub(crate) fn tests() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../tests")
}

/// The folder of the library, the root `std` of every program that has
/// none of its own.
pub(crate) fn library() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../library")
}

/// The folder of the examples, each a whole program.
fn examples() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../examples")
}

/// The folders beside `tests/` whose every file is a program of the
/// suite, checked whole, under the name of the folder: each file of the
/// library, and each example, which is built (`tests/CLAUDE.md`, The
/// library and the examples).
const BESIDE: [&str; 2] = ["library/", "examples/"];

/// Whether a program is a file of the library or an example.
pub(crate) fn beside(program: &str) -> bool {
    BESIDE.iter().any(|folder| program.starts_with(folder))
}

/// How a run takes a program it owes.
#[derive(Clone, Copy)]
pub(crate) enum Taken {
    /// Checked as any program, where what the compiler says differs
    /// from its marks at exactly these lines.
    Failing(&'static [Differs]),
    /// Left out of every run but one whose filter names it: it runs a
    /// budget of the default limits out, and spends the whole budget at
    /// each place it passes one, under each tuning.
    KeptOut,
}

/// A line where a program owed differs from its marks: a file, named as
/// a program is, a line and a code, as a mark names them.
#[derive(Clone, Copy)]
pub(crate) enum Differs {
    /// Said there, and no mark says it.
    Said(&'static str, u32, &'static str),
    /// Marked there, and not said.
    NotSaid(&'static str, u32, &'static str),
}

impl Differs {
    /// Whether the compiler says it, and where, as a mark stands.
    pub(crate) fn at(self) -> Result<(bool, Expected), String> {
        let (said, (file, line, code)) = match self {
            Self::Said(file, line, code) => (true, (file, line, code)),
            Self::NotSaid(file, line, code) => (false, (file, line, code)),
        };
        let folder = match beside(file) {
            true => tests().join(".."),
            false => tests(),
        };
        let code = code
            .parse::<Code>()
            .map_err(|_| format!("  `runner::OWED` names {code}, which is no code\n"))?;
        Ok((said, (real(&folder.join(file)), line, code)))
    }
}

/// The programs known to fail and owed (`tests/CLAUDE.md`, Owed), each
/// with how a run takes it and its cause in a few words, whose whole is
/// the group of `scratchpad/specification/failing.md` it names. The net
/// of programs passes where exactly these fail, each that is checked at
/// exactly the lines it lists: one that passes, or says one more or one
/// fewer, fails it. A line goes in the commit that closes its cause.
pub(crate) const OWED: [(&str, Taken, &str); 0] = [];

/// How a run takes a program owed, and its cause, where `OWED` lists it.
pub(crate) fn owed(program: &str) -> Option<(Taken, &'static str)> {
    OWED.iter()
        .find(|(name, _, _)| *name == program)
        .map(|&(_, taken, cause)| (taken, cause))
}

/// Whether a run leaves a program out: it is kept out (`Taken::KeptOut`)
/// and no filter of the run is a part of its path.
pub(crate) fn kept_out(program: &str, filters: &[String]) -> bool {
    OWED.iter()
        .any(|(name, taken, _)| *name == program && matches!(taken, Taken::KeptOut))
        && !filters
            .iter()
            .any(|filter| program.contains(filter.as_str()))
}

/// The programs under `tests/`, and the files of the library and the
/// examples, whose path holds one of the filters, or all of them with no
/// filter, and none of the parts `except` holds, in the order of their
/// paths.
pub(crate) fn programs(filters: &[String], except: &[String]) -> Vec<(String, PathBuf)> {
    let mut programs = Vec::new();
    collect(&tests(), "", &mut programs);
    for (folder, directory) in BESIDE.into_iter().zip([library(), examples()]) {
        let entries = std::fs::read_dir(&directory)
            .unwrap_or_else(|error| panic!("cannot read {}: {error}", directory.display()));
        for entry in entries {
            let path = entry.expect("an entry of a directory").path();
            let name = path.file_name().expect("an entry has a name");
            let name = format!("{folder}{}", name.to_string_lossy());
            if path.is_file() && name.ends_with(".lus") {
                programs.push((name, path));
            }
        }
    }
    programs.sort();
    programs.retain(|(name, _)| {
        (filters.is_empty() || filters.iter().any(|filter| name.contains(filter.as_str())))
            && !except.iter().any(|part| name.contains(part.as_str()))
    });
    programs
}

/// Runs a piece of work, and gives the message of its panic where it has
/// one. The caller sets the hook that keeps a panic from being written
/// when it happens.
pub(crate) fn caught<T>(work: impl FnOnce() -> T) -> Result<T, String> {
    catch_unwind(AssertUnwindSafe(work)).map_err(|panic| {
        panic
            .downcast_ref::<&str>()
            .map(|message| (*message).to_owned())
            .or_else(|| panic.downcast_ref::<String>().cloned())
            .unwrap_or_default()
    })
}

/// Runs a piece of work on a thread with the stack a walk of the tests
/// needs: a walk of a term nests as the term does.
pub(crate) fn on_large_stack<T: Send>(work: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(scope, work)
            .expect("a thread starts")
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
}

/// The base of the library the programs share, checked within the
/// limits given: once for each set of limits a run checks under, on
/// first use. A thread that asks while it is made waits for it. It is
/// the root `std` with no path, so it holds what every run loads, the
/// modules bare in every file and the modules of roles with what they
/// reach. Every program is checked over it, and takes a module of it
/// where the module is the same (`luminus_cli::Base`); a module of the
/// library beyond those is checked by the first program that reaches
/// it and kept in the base for the programs after it. A program with a
/// library of its own takes none. A base whose check panicked fails
/// every program over it with its message (`made_once`).
pub(crate) fn base(limits: Limits) -> Arc<Base> {
    type Bases = Mutex<Vec<(Limits, Arc<OnceLock<Result<Arc<Base>, String>>>)>>;
    static BASES: Bases = Mutex::new(Vec::new());
    let cell = {
        let mut bases = BASES.lock().expect("no base is made under the lock");
        match bases.iter().find(|(made, _)| *made == limits) {
            Some((_, cell)) => Arc::clone(cell),
            None => {
                let cell = Arc::default();
                bases.push((limits, Arc::clone(&cell)));
                cell
            }
        }
    };
    made_once(&cell, || {
        let start = Instant::now();
        let roots = [(LIBRARY.to_owned(), library())];
        let sources = Sources::load(&roots, &[], &Map::default(), TARGET, available_threads())
            .expect("the library of the tests is read");
        let base = Arc::new(Base::new(&sources, limits).0);
        let said = tunings(Tunings::All, "")
            .into_iter()
            .find(|(tuned, _)| *tuned == limits)
            .map_or("as written", |(_, said)| said);
        COSTS.took(
            start.elapsed(),
            "the bases of the library",
            format!("the base of the library, {said}"),
        );
        base
    })
}

/// What a cell holds, made by the first thread that asks; a thread that
/// asks while it is made waits for it. Where the making panics, its
/// message is kept, and every thread that asks after panics with it: the
/// work is not done again.
pub(crate) fn made_once<T: Clone>(
    cell: &OnceLock<Result<T, String>>,
    make: impl FnOnce() -> T,
) -> T {
    match cell.get_or_init(|| caught(make)) {
        Ok(made) => made.clone(),
        Err(message) => panic!("the making of what the programs share panicked: {message}"),
    }
}

/// The base a check under a tuning runs over. In the run of a commit
/// it takes the modules of the library from the base of the default
/// limits (`luminus_cli::Base::within`), as the checks as written left
/// them, and checks the modules of the program within the tuning: a
/// tuning checks what the program writes, and each module of the
/// library is checked once in the run. The run that closes a phase
/// checks the library within each tuning (`base`), as it tunes each file
/// of the library. Made once for each tuning, on first use, O(1).
fn tuned_base(run: Tunings, limits: Limits) -> Arc<Base> {
    if run != Tunings::Commit || limits == Limits::default() {
        return base(limits);
    }
    static WITHIN: Mutex<Vec<(Limits, Arc<Base>)>> = Mutex::new(Vec::new());
    let mut within = WITHIN.lock().expect("no base is made under the lock");
    if let Some((_, made)) = within.iter().find(|(made, _)| *made == limits) {
        return Arc::clone(made);
    }
    let made = Arc::new(Base::within(&base(Limits::default()), limits, &[LIBRARY]));
    within.push((limits, Arc::clone(&made)));
    made
}

/// Checks the files of a program, loaded for `TARGET`, over the base of
/// the limits given (`base`), and counts each module of the library the
/// run checked itself (`Costs`), where the program's `std` is the
/// library.
pub(crate) fn check_over(program: &Program, limits: Limits, sources: &Sources) -> Report {
    check_for(program, (limits, TARGET), sources)
}

/// `check_over`, for files loaded for `target`: the module `std.target`
/// the compiler writes for another target is another module of the same
/// name, which the base keeps beside the first.
pub(crate) fn check_for(
    program: &Program,
    (limits, target): (Limits, Target),
    sources: &Sources,
) -> Report {
    counted(program, (limits, target), base(limits).check(sources))
}

/// Counts each module of the library a check of a program for a target
/// and within these limits checked itself (`Costs`), where the
/// program's `std` is the library.
fn counted(program: &Program, (limits, target): (Limits, Target), report: Report) -> Report {
    if program
        .roots
        .iter()
        .any(|(root, folder)| root == LIBRARY && *folder == library())
    {
        COSTS.checked((limits, target), &report);
    }
    report
}

/// Where the cost of a run of the programs went, said at its end so that
/// a cost that grows is seen the day it grows: each module of the
/// library a run checked itself, by how many times under each
/// set of limits, the time of each kind of piece of work, and the
/// costliest pieces. The count of checks is exact; a time only ranks.
/// Each count is O(1) under a lock, once a module checked.
pub(crate) struct Costs {
    /// Each target and set of limits the run checked for, in the order
    /// first met: `std.target` is one module for each target.
    limits: Mutex<Vec<(Limits, Target)>>,
    /// Each module of `std` a run checked itself, by its name,
    /// with how many runs checked it for each target and set of limits,
    /// by its place in `limits`.
    modules: Mutex<Map<String, Vec<usize>>>,
    /// Each piece of work, named, with its kind and how long it took.
    work: Mutex<Vec<(Duration, &'static str, String)>>,
}

/// The costs of the run of this process.
pub(crate) static COSTS: LazyLock<Costs> = LazyLock::new(|| Costs {
    limits: Mutex::default(),
    modules: Mutex::default(),
    work: Mutex::default(),
});

/// How many lines of each list the costs of a run write.
const COSTS_WRITTEN: usize = 12;

impl Costs {
    /// Counts the modules of the library a run for a target and within
    /// these limits checked itself.
    fn checked(&self, limits: (Limits, Target), report: &Report) {
        let of_library = |module: &&String| {
            module.starts_with(LIBRARY) && module[LIBRARY.len()..].starts_with('.')
        };
        if !report
            .checked_of_roots()
            .iter()
            .any(|module| of_library(&module))
        {
            return;
        }
        let at = {
            let mut all = self.limits.lock().expect("no count panics");
            match all.iter().position(|made| *made == limits) {
                Some(at) => at,
                None => {
                    all.push(limits);
                    all.len() - 1
                }
            }
        };
        let mut modules = self.modules.lock().expect("no count panics");
        for module in report.checked_of_roots().iter().filter(of_library) {
            let counts = modules.entry(module.clone()).or_default();
            if counts.len() <= at {
                counts.resize(at + 1, 0);
            }
            counts[at] += 1;
        }
    }

    /// Notes a piece of work, its kind and how long it took: a check as
    /// written, a tuning by how a failure says it, the meetings, a base.
    pub(crate) fn took(&self, took: Duration, kind: &'static str, named: String) {
        let mut work = self.work.lock().expect("no count panics");
        work.push((took, kind, named));
    }

    /// Writes the costs of the run: how many times the modules of the
    /// library were checked, the most checked first, and the costliest
    /// pieces of work, with the time of all of them. Gives each module a
    /// run checked more than once for one target within one set of
    /// limits, which a base keeps once checked (`luminus_cli::Base`):
    /// each is a failure.
    pub(crate) fn write(&self) -> Vec<String> {
        let counted = self.modules.lock().expect("no count panics");
        let mut modules: Vec<(&String, usize)> = counted
            .iter()
            .map(|(module, counts)| (module, counts.iter().sum()))
            .collect();
        modules.sort_by(|one, other| other.1.cmp(&one.1).then(one.0.cmp(other.0)));
        let checks: usize = modules.iter().map(|(_, count)| *count).sum();
        let limits = self.limits.lock().expect("no count panics").len();
        eprintln!(
            "costs: {checks} checks of {} modules of the library, \
             for {limits} targets and sets of limits",
            modules.len()
        );
        for (module, count) in modules.iter().take(COSTS_WRITTEN) {
            eprintln!("  {count:>6}  {module}");
        }
        let mut work = self.work.lock().expect("no count panics");
        work.sort_by_key(|one| std::cmp::Reverse(one.0));
        let all: Duration = work.iter().map(|(took, _, _)| *took).sum();
        eprintln!(
            "costs: {} pieces of work, {:.0} s on every thread, by kind:",
            work.len(),
            all.as_secs_f64()
        );
        // Each kind with its pieces, their time and the longest, the
        // costliest kind first. O(the pieces).
        let mut kinds: Vec<(&str, usize, Duration, Duration)> = Vec::new();
        for (took, kind, _) in work.iter() {
            match kinds.iter_mut().find(|(made, ..)| made == kind) {
                Some((_, pieces, sum, longest)) => {
                    *pieces += 1;
                    *sum += *took;
                    *longest = (*longest).max(*took);
                }
                None => kinds.push((kind, 1, *took, *took)),
            }
        }
        kinds.sort_by_key(|(.., sum, _)| std::cmp::Reverse(*sum));
        for (kind, pieces, sum, longest) in kinds {
            eprintln!(
                "  {:>6.0} s  {pieces:>5} pieces, the longest {:>5.1} s: {kind}",
                sum.as_secs_f64(),
                longest.as_secs_f64()
            );
        }
        eprintln!("costs: the costliest pieces:");
        for (took, _, named) in work.iter().take(COSTS_WRITTEN) {
            eprintln!("  {:>6.1} s  {named}", took.as_secs_f64());
        }
        counted
            .iter()
            .filter(|(_, counts)| counts.iter().any(|count| *count > 1))
            .map(|(module, counts)| {
                format!(
                    "FAILED {module}\n  checked {} times for one target within one set of limits: a base keeps \
                     a module once checked\n",
                    counts.iter().max().copied().unwrap_or_default()
                )
            })
            .collect()
    }
}

/// One mark, or one diagnostic, as the two are compared: the file, the
/// line, and the code, which tells an error from a warning.
type Expected = (PathBuf, u32, Code);

/// The target every program is checked for, on every machine, so that a
/// program says the same wherever it runs.
pub(crate) const TARGET: Target = Target::Arm64Apple;

/// The file of a program that says what its folder is to the run.
pub(crate) const MAIN: &str = "main.lus";
/// The root every program has, and its folder under `tests/`.
pub(crate) const LIBRARY: &str = "std";

/// Adds every program under a directory, with its path under `tests/`:
/// a `.lus` file, or a folder that holds a `main.lus`.
fn collect(directory: &Path, under: &str, programs: &mut Vec<(String, PathBuf)>) {
    let entries = std::fs::read_dir(directory)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", directory.display()));
    for entry in entries {
        let path = entry.expect("an entry of a directory").path();
        let name = path.file_name().expect("an entry has a name");
        let name = format!("{under}{}", name.to_string_lossy());
        if path.is_dir() {
            if path.join(MAIN).is_file() {
                programs.push((name, path));
            } else {
                collect(&path, &format!("{name}/"), programs);
            }
        } else if name.ends_with(".lus") {
            programs.push((name, path));
        }
    }
}

/// Every `.lus` file under a directory.
fn files_under(directory: &Path, files: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(directory) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            files_under(&path, files);
        } else if path.extension().is_some_and(|extension| extension == "lus") {
            files.push(path);
        }
    }
}

/// What a program is to the run: its roots, the paths the run names, and
/// every file whose marks count.
#[derive(Clone)]
pub(crate) struct Program {
    pub(crate) name: String,
    pub(crate) roots: Vec<(String, PathBuf)>,
    /// Where each root was listed, where the program lists its roots: the
    /// file and the line of its `//~ ROOT`.
    pub(crate) listed: Vec<(PathBuf, u32)>,
    pub(crate) paths: Vec<PathBuf>,
    pub(crate) files: Vec<PathBuf>,
    /// The path the program is built from, the root module whose `main`
    /// runs, where it is marked `//~ BUILD` or `//~ RUN`.
    pub(crate) built: Option<PathBuf>,
}

/// Whether a text marks its file the root module of a build: `BUILD`,
/// or `RUN`, which is built to run.
fn marks_build(text: &str) -> bool {
    text.lines().any(|line| {
        line.split("//~")
            .skip(1)
            .any(|mark| mark.trim() == BUILD || ran::is_run(mark))
    })
}

/// The mark of the root module of a build.
const BUILD: &str = "BUILD";

impl Program {
    pub(crate) fn new(name: &str, path: &Path) -> Result<Self, String> {
        let library = library();
        if !path.is_dir() {
            let text = read_text(path)?;
            return Ok(Self {
                name: name.to_owned(),
                roots: vec![(LIBRARY.to_owned(), library)],
                listed: Vec::new(),
                paths: vec![path.to_owned()],
                files: vec![path.to_owned()],
                // An example is a whole program, so it is built.
                built: (marks_build(&text) || name.starts_with(BESIDE[1])).then(|| path.to_owned()),
            });
        }
        let mut files = Vec::new();
        files_under(path, &mut files);
        files.sort();
        let mut entries: Vec<PathBuf> = std::fs::read_dir(path)
            .map_err(|error| format!("  {error}\n"))?
            .flatten()
            .map(|entry| entry.path())
            .collect();
        entries.sort();
        let paths = entries
            .iter()
            .filter(|entry| entry.is_file() && entry.extension().is_some_and(|e| e == "lus"))
            .cloned()
            .collect();
        // The roots the program lists, or its folders.
        let main = path.join(MAIN);
        let text = read_text(&main)?;
        let mut roots = Vec::new();
        let mut listed = Vec::new();
        for (index, line) in text.lines().enumerate() {
            for mark in line.split("//~").skip(1) {
                if let Some(root) = mark.trim().strip_prefix("ROOT ") {
                    let Some((root, directory)) = root.trim().split_once('=') else {
                        return Err(format!(
                            "  line {}: a root is `//~ ROOT name=path`\n",
                            index + 1
                        ));
                    };
                    roots.push((root.to_owned(), path.join(directory)));
                    listed.push((main.clone(), index as u32 + 1));
                }
            }
        }
        if listed.is_empty() {
            for entry in entries.iter().filter(|entry| entry.is_dir()) {
                let root = entry.file_name().expect("an entry has a name");
                roots.push((root.to_string_lossy().into_owned(), entry.clone()));
            }
            if !roots.iter().any(|(root, _)| root == LIBRARY) {
                roots.push((LIBRARY.to_owned(), library));
            }
        }
        Ok(Self {
            name: name.to_owned(),
            roots,
            listed,
            paths,
            files,
            built: marks_build(&text).then_some(main),
        })
    }

    /// The files of the program, with the text of a file, by its path as
    /// the file system names it, where it is not the one on disk; a
    /// build where the program is marked one.
    pub(crate) fn sources(&self, texts: &Map<PathBuf, String>) -> Result<Sources, String> {
        self.sources_on(texts, available_threads())
    }

    /// The files of the program as `sources` reads them, read and
    /// checked on `threads`.
    pub(crate) fn sources_on(
        &self,
        texts: &Map<PathBuf, String>,
        threads: usize,
    ) -> Result<Sources, String> {
        let mut sources = Sources::load(&self.roots, &self.paths, texts, TARGET, threads)
            .map_err(|error| format!("  {error}\n"))?;
        if let Some(built) = &self.built
            && !sources.build(built)
        {
            return Err(format!(
                "  {} is built and no path names it\n",
                built.display()
            ));
        }
        Ok(sources)
    }
}

/// The text of a file of a program, read as the compiler reads one: its
/// bytes, a byte that is no UTF-8 standing as a character that starts no
/// token (`language/syntax.md`, Tokens).
pub(crate) fn read_text(path: &Path) -> Result<String, String> {
    let bytes = std::fs::read(path).map_err(|error| format!("  {error}\n"))?;
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}

/// A path as the file system names it, so that one file is one key
/// however it was reached.
pub(crate) fn real(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| path.to_owned())
}

/// A program and what the compiler says of it.
pub(crate) struct Checked<'program> {
    pub(crate) program: &'program Program,
    pub(crate) sources: Sources,
    pub(crate) report: Report,
}

impl<'program> Checked<'program> {
    /// Checks a program once, with the text of a file, by its path as the
    /// file system names it, where it is not the one on disk.
    pub(crate) fn once(
        program: &'program Program,
        texts: &Map<PathBuf, String>,
    ) -> Result<Self, String> {
        let failed = |error| format!("  {error}\n");
        // A program of `syntax/` is about what the parser says of it.
        let (sources, report) = if program.name.starts_with("syntax/") {
            let path = &program.paths[0];
            let text = match texts.get(&real(path)) {
                Some(text) => text.clone(),
                None => read_text(path)?,
            };
            let named = path.to_string_lossy().into_owned();
            let sources = Sources::from_texts(vec![(named, text)]).map_err(failed)?;
            let report = check_syntax(&sources);
            (sources, report)
        } else {
            let sources = program.sources(texts)?;
            let report = check_over(program, Limits::default(), &sources);
            (sources, report)
        };
        Ok(Self {
            program,
            sources,
            report,
        })
    }

    /// Checks a program as `once` does, and again under each tuning of
    /// `tunings` the run takes (`tuning_holds`).
    pub(crate) fn new(
        program: &'program Program,
        texts: &Map<PathBuf, String>,
        run: Tunings,
    ) -> Result<Self, String> {
        let checked = Self::once(program, texts)?;
        if program.name.starts_with("syntax/") {
            return Ok(checked);
        }
        for (limits, said) in tunings(run, &program.name) {
            tuning_holds(
                program,
                &checked.sources,
                &checked.report,
                (limits, run),
                said,
            )?;
        }
        Ok(checked)
    }

    /// The file and the line a place is marked at: its own, or for a
    /// root, where the program lists it.
    fn marked_at(&self, place: Location) -> (PathBuf, u32) {
        let source = self.sources.source(place.file);
        let line = source.line_column(place.start).line;
        if place.file.index() == self.sources.files().len()
            && let Some(listed) = self.program.listed.get(line as usize - 1)
        {
            return (real(&listed.0), listed.1);
        }
        (real(Path::new(source.path)), line)
    }

    pub(crate) fn expected(&self, diagnostic: &Diagnostic<Location>) -> Expected {
        let (file, line) = self.marked_at(diagnostic.place);
        (file, line, diagnostic.code)
    }

    /// Writes a diagnostic in its text form, under a failure.
    pub(crate) fn write(&self, diagnostic: &Diagnostic<Location>, how: &mut String) {
        write(&self.sources, diagnostic, how);
    }
}

/// Writes a diagnostic of a run in its text form, under a failure.
pub(crate) fn write(sources: &Sources, diagnostic: &Diagnostic<Location>, how: &mut String) {
    let mut written = String::new();
    write_text(diagnostic, sources, &mut written);
    for line in written.lines() {
        writeln!(how, "    {line}").unwrap();
    }
}

/// The definitions a tuning of the run did not answer: each budget
/// passed under it where the check as written passed none there, with
/// the tuning, the program and where it was said, in the order found.
pub(crate) static UNANSWERED: Mutex<Vec<(&'static str, String)>> = Mutex::new(Vec::new());

/// What the run says of `UNANSWERED` at its end: for each tuning, how
/// many definitions it did not answer, and which. Nothing where every
/// tuning answered.
pub(crate) fn unanswered_said() -> String {
    let unanswered = UNANSWERED.lock().expect("no piece panics under the lock");
    let mut tunings: Vec<&'static str> = Vec::new();
    for (tuning, _) in unanswered.iter() {
        if !tunings.contains(tuning) {
            tunings.push(tuning);
        }
    }
    let mut said = String::new();
    for tuning in tunings {
        let mut places: Vec<&str> = unanswered
            .iter()
            .filter(|(of, _)| *of == tuning)
            .map(|(_, place)| place.as_str())
            .collect();
        places.sort_unstable();
        writeln!(
            said,
            "unanswered {tuning}: {} definitions, each a budget passed",
            places.len()
        )
        .unwrap();
        for place in places {
            writeln!(said, "  {place}").unwrap();
        }
    }
    said
}

/// Checks a program again under one tuning of a run, on a thread of the
/// room its stacks are said to have, over the base of the tuning in that
/// run (`tuned_base`), against the report of its check as written: no
/// answer depends on how a check runs, so the report is the same. A
/// budget passed is no answer (`errors.md`, Limits): a tuning changes the
/// work a check does, so where one passes a budget the check as written
/// did not, its report is not compared, and the definition is noted as
/// one the tuning did not answer (`UNANSWERED`). The check as written
/// must answer: its report is the one the marks are read against.
pub(crate) fn tuning_holds(
    program: &Program,
    sources: &Sources,
    report: &Report,
    (limits, run): (Limits, Tunings),
    said: &'static str,
) -> Result<(), String> {
    let passed = |report: &Report| -> Vec<Location> {
        report
            .diagnostics()
            .iter()
            .filter(|diagnostic| diagnostic.code == Code::BudgetPassed)
            .map(|diagnostic| diagnostic.place)
            .collect()
    };
    // Named after the program: a walk that nests with no guard
    // overflows the thread, and the message names the program.
    let tuned = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name(program.name.clone())
            .stack_size(limits.tuning.stacks.room)
            .spawn_scoped(scope, || {
                counted(
                    program,
                    (limits, TARGET),
                    tuned_base(run, limits).check(sources),
                )
            })
            .expect("a thread starts")
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    });
    let written = passed(report);
    let unanswered: Vec<Location> = passed(&tuned)
        .into_iter()
        .filter(|place| !written.contains(place))
        .collect();
    if !unanswered.is_empty() {
        let repository = real(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../.."));
        let mut noted = UNANSWERED.lock().expect("no piece panics under the lock");
        for place in unanswered {
            let source = sources.source(place.file);
            let line = source.line_column(place.start).line;
            let file = real(Path::new(source.path));
            let file = file.strip_prefix(&repository).unwrap_or(&file);
            let at = (said, format!("{}:{line}", file.display()));
            if !noted.contains(&at) {
                noted.push(at);
            }
        }
        return Ok(());
    }
    if tuned.diagnostics() != report.diagnostics() || tuned.not_checked() != report.not_checked() {
        let mut how = format!("  the report differs {said}:\n");
        for diagnostic in tuned.diagnostics() {
            write(sources, diagnostic, &mut how);
        }
        return Err(how);
    }
    Ok(())
}

/// One mark: where it stands and its code, and the fields of `data` it
/// names, each with the text its value writes.
pub(crate) struct Mark {
    pub(crate) at: Expected,
    pub(crate) data: Vec<(String, String)>,
}

impl Mark {
    /// Whether each field the mark names is a field of the diagnostic's
    /// `data` whose value writes the text marked. A field the mark does
    /// not name is not compared.
    pub(crate) fn holds(&self, diagnostic: &Diagnostic<Location>) -> bool {
        self.data.iter().all(|(name, text)| {
            diagnostic
                .message
                .value(name)
                .is_some_and(|value| value.written() == *text)
        })
    }
}

/// The marks of a program: each `//~ ERROR LUS0001` or `//~ WARNING
/// LUS2053` of a line, with its line, and after the code any fields of
/// `data` as `name="text"`, where `\"` and `\\` stand for `"` and `\`.
/// A mark is read from the text of the line, whatever the tokens are, and
/// several may stand on one line.
pub(crate) fn marks(file: &Path, text: &str) -> Result<Vec<Mark>, String> {
    let mut marks = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let number = index as u32 + 1;
        for mark in line.split("//~").skip(1) {
            // A root the program lists, a build, a rule the program is
            // for, and what a program that runs does are no marks of what
            // is reported.
            if mark.trim_start().starts_with("ROOT ")
                || mark.trim_start().starts_with("RULE ")
                || mark.trim() == BUILD
                || ran::is_run(mark)
                || ran::is_prints(mark)
            {
                continue;
            }
            let wrong = || {
                format!(
                    "  line {number}: a mark is `//~ ERROR LUS0001` or `//~ WARNING \
                     LUS2053`, with a code the compiler has, and after it only fields \
                     of its data as `name=\"text\"`\n"
                )
            };
            let mut words = mark.trim_start().splitn(3, char::is_whitespace);
            let severity = match words.next() {
                Some("ERROR") => Severity::Error,
                Some("WARNING") => Severity::Warning,
                _ => return Err(wrong()),
            };
            let code = words
                .next()
                .and_then(|word| word.parse::<Code>().ok())
                .ok_or_else(wrong)?;
            if code.severity() != severity {
                let word = severity_word(code.severity());
                return Err(format!(
                    "  line {number}: {code} is marked `//~ {word} {code}`\n"
                ));
            }
            let data = fields(words.next().unwrap_or("")).ok_or_else(wrong)?;
            marks.push(Mark {
                at: (file.to_owned(), number, code),
                data,
            });
        }
    }
    Ok(marks)
}

/// The fields `name="text" name="text"` of a mark, or nothing where the
/// rest is not of that form. O(the rest).
fn fields(rest: &str) -> Option<Vec<(String, String)>> {
    let mut fields = Vec::new();
    let mut rest = rest.trim_start();
    while !rest.is_empty() {
        let (name, after) = rest.split_once("=\"")?;
        if name.is_empty()
            || !name
                .bytes()
                .all(|byte| byte.is_ascii_lowercase() || byte == b'_')
        {
            return None;
        }
        let mut text = String::new();
        let mut characters = after.char_indices();
        let end = loop {
            match characters.next()? {
                (at, '"') => break at,
                (_, '\\') => text.push(characters.next()?.1),
                (_, character) => text.push(character),
            }
        };
        fields.push((name.to_owned(), text));
        rest = after[end + 1..].trim_start();
    }
    Some(fields)
}

pub(crate) fn severity_word(severity: Severity) -> &'static str {
    match severity {
        Severity::Error => "ERROR",
        Severity::Warning => "WARNING",
    }
}

/// Which tunings a run checks a program again under (`tests/CLAUDE.md`,
/// Running, says which run is made when).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Tunings {
    /// None: each program is checked as written, against its marks and
    /// with its fixes, and nothing else. The quick run, while a session
    /// works, of every program.
    None,
    /// The whole run, once a task is whole, before its commits land:
    /// every tuning on the programs of `tests/`, but a collection at
    /// every turn only on the programs about computing, each over the
    /// library as written (`tuned_base`).
    Commit,
    /// Every tuning on every program and on the library: the run that
    /// closes a phase.
    All,
}

impl Tunings {
    /// The tunings a run asks for among its arguments, which it takes
    /// out: `tunings=all`, `tunings=none`, or neither for those of a
    /// commit.
    pub(crate) fn take(arguments: &mut Vec<String>) -> Self {
        let mut taken = Self::Commit;
        arguments.retain(|argument| match argument.as_str() {
            "tunings=all" => {
                taken = Self::All;
                false
            }
            "tunings=none" => {
                taken = Self::None;
                false
            }
            _ => true,
        });
        taken
    }
}

/// Whether a program is about how the machine computes: those are the
/// programs the whole run of a task checks with a collection at every
/// turn. That check costs a collection for each turn of the machine,
/// each what the check holds then, so the programs that run the
/// machine the most at the least cost take it in every whole run, and
/// the run that closes a phase takes it on all.
fn about_computing(program: &str) -> bool {
    ["computation/", "loops/"]
        .iter()
        .any(|folder| program.starts_with(folder))
}

/// The limits a program is checked under beside the default, each with
/// how a failure says it: every field of `Tuning` and of `Shortcuts` at
/// its extremes. `Tuning` is destructured with no rest, so a field added
/// does not compile until it is run here.
///
/// The run that closes a phase puts each field at its extreme in a check
/// of its own, so that a difference names its field. The whole run puts
/// the fields of one check together where none is a value of another's:
/// the collections, when the count is replayed and the certificate in
/// one check, the shortcuts, the stacks and the wakes held to a
/// statement's end in another. Each extreme is then checked on every
/// program as in the closing run, in two checks of the program where its
/// own would take five: each check
/// of a program beside the one as written costs about that check again,
/// whichever fields it moves.
///
/// The library is tuned only in the run that closes a phase: each file
/// of it and each example, and each module of it a program reaches
/// (`tuned_base`). A definition of the library that passes a budget runs
/// it out at each tuning, and with nothing kept read again what the walk
/// keeps is found again at each step, so the modules of the library cost
/// there ten to twenty times their check as written, the most of a run.
pub(crate) fn tunings(run: Tunings, program: &str) -> Vec<(Limits, &'static str)> {
    let Tuning {
        collection: _,
        shortcuts:
            Shortcuts {
                kept: _,
                mentions: _,
                values: _,
                pairs: _,
                types: _,
                neutral_types: _,
                through: _,
                walked: _,
                computing: _,
                single: _,
                stuck: _,
                compared_heads: _,
                called: _,
                conditions: _,
                linear_forms: _,
                hypotheses: _,
            },
        stacks: Stacks { room: _, first: _ },
        woken: _,
        replayed: _,
        events: _,
    } = Tuning::default();
    let tuned = |tuning| Limits {
        tuning,
        ..Limits::default()
    };
    let often = |during| Tuning {
        collection: Collection { during, after: 0 },
        ..Tuning::default()
    };
    // What a solution woke is taken up only when the statement around it
    // ends: a rule that meets an unknown waits for it, and none is spared
    // by a wake taken up early.
    let held_to_statement_end = Woken::AtStatementEnd;
    // The count replayed once each definition is whole, not over each
    // statement as it is finished: the engine reads the same events in
    // the same order.
    let whole = Replayed::Whole;
    // No shortcut, no collection, and the walks on the smallest stacks,
    // crossing to another often; the events of each form read against
    // the order of the text, which says a fault where one is out of it.
    let plain = Tuning {
        collection: Collection {
            during: usize::MAX,
            after: usize::MAX,
        },
        shortcuts: Shortcuts {
            computing: true,
            ..Shortcuts::NONE
        },
        stacks: Stacks::SMALLEST,
        events: Events::Read,
        ..Tuning::default()
    };
    let mut tunings = Vec::new();
    if run == Tunings::None || run == Tunings::Commit && beside(program) {
        return tunings;
    }
    // A collection at every turn of the machine, and at every turn it
    // may run at where a run wrote an older cell several times between
    // two: no rule holds a value a collection moves.
    if run == Tunings::All || about_computing(program) {
        tunings.push((tuned(often(0)), "where collections run at every turn"));
    }
    if run == Tunings::All {
        tunings.extend([
            (tuned(often(1)), "where collections run often"),
            (
                tuned(Tuning {
                    woken: held_to_statement_end,
                    ..Tuning::default()
                }),
                "where what a solution wakes is held to the end of its statement",
            ),
            (
                tuned(Tuning {
                    replayed: whole,
                    ..Tuning::default()
                }),
                "where the count is replayed once each definition is whole",
            ),
            (
                tuned(plain),
                "with no shortcut, no collection and the smallest stacks, the events of each \
                 form read against the text",
            ),
        ]);
    } else {
        tunings.extend([
            (
                tuned(Tuning {
                    replayed: whole,
                    ..often(1)
                }),
                "where collections run often, and the count is replayed once each definition \
                 is whole",
            ),
            (
                tuned(Tuning {
                    woken: held_to_statement_end,
                    ..plain
                }),
                "with no shortcut, no collection and the smallest stacks, the events of each \
                 form read against the text, where what a solution wakes is held to the end of \
                 its statement",
            ),
        ]);
    }
    // A function computed in binary that has a definition answers by it:
    // on the numbers the programs write, in more steps than a test waits
    // for, so within a smaller bound. The programs that pass it pass 2^22
    // steps too, so a greater one would only be paid for in steps that
    // are then not compared.
    tunings.push((
        Limits {
            steps: 1 << 18,
            ..tuned(Tuning {
                shortcuts: Shortcuts {
                    computing: false,
                    ..Shortcuts::ALL
                },
                ..Tuning::default()
            })
        },
        "where a function computed in binary answers by its definition",
    ));
    tunings
}

#[cfg(test)]
mod tests {
    /// A panic where what the programs share is made fails each program
    /// that asks for it, and the making is not done again.
    #[test]
    fn a_making_that_panicked_is_not_done_again() {
        use super::{OnceLock, caught, made_once};
        let cell = OnceLock::new();
        let made = std::cell::Cell::new(0);
        for _ in 0..3 {
            let asked = caught(|| {
                made_once(&cell, || -> u32 {
                    made.set(made.get() + 1);
                    panic!("the making fails")
                })
            });
            assert!(asked.is_err_and(|message| message.contains("the making fails")));
        }
        assert_eq!(made.get(), 1);
    }
}
