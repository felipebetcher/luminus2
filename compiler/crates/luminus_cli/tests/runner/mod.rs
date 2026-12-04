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
//! started for a program and no output is parsed, so a program costs what
//! checking it costs. A panic of the compiler is caught and is the
//! failure of its program, as in compiletest's executor.

// Each test uses a part of this.
#![allow(dead_code)]

use std::fmt::Write;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};

use std::sync::{Arc, LazyLock, Mutex, OnceLock};
use std::time::{Duration, Instant};

use luminus_cli::{Base, Report, Sources, Target, available_threads, check_syntax};
use luminus_diagnostics::{Code, Diagnostic, Location, Severity, Sources as _, write_text};
use luminus_rules::{Collection, Limits, Replayed, Shortcuts, Stacks, Tuning, Woken};
use luminus_structures::Map;

/// The folder of the programs.
pub fn tests() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../tests")
}

/// The folder of the library, the root `std` of every program that has
/// none of its own.
pub fn library() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../library")
}

/// The folder of the examples, each a whole program.
pub fn examples() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../examples")
}

/// The folders beside `tests/` whose every file is a program of the
/// suite, checked whole, under the name of the folder: each file of the
/// library, and each example, which is built (`tests/CLAUDE.md`, The
/// library and the examples).
pub const BESIDE: [&str; 2] = ["library/", "examples/"];

/// Whether a program is a file of the library or an example.
pub fn beside(program: &str) -> bool {
    BESIDE.iter().any(|folder| program.starts_with(folder))
}

/// How a run takes a program it owes.
#[derive(Clone, Copy)]
pub enum Taken {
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
pub enum Differs {
    /// Said there, and no mark says it.
    Said(&'static str, u32, &'static str),
    /// Marked there, and not said.
    NotSaid(&'static str, u32, &'static str),
}

impl Differs {
    /// Whether the compiler says it, and where, as a mark stands.
    pub fn at(self) -> Result<(bool, Expected), String> {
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
/// fewer, fails it. A line goes in the commit that closes its cause, and
/// the list when it is empty.
pub const OWED: [(&str, Taken, &str); 6] = [
    (
        "library/rounding.lus",
        Taken::Failing(&[Differs::Said("library/rounding.lus", 3736, "LUS2001")]),
        "line 3736: a `match` on `sign_bit(b) + 0` whose motive abstracts `sign_bit(b)` is of a `match` that waits on the sum opened by its body, which conversion does not read as the sum (`matching/refined_sum_occurrence.lus`)",
    ),
    (
        "matching/refined_sum_occurrence.lus",
        Taken::Failing(&[Differs::Said(
            "matching/refined_sum_occurrence.lus",
            10,
            "LUS2001",
        )]),
        "a `match` on `pick(b) + 0` whose motive abstracts `pick(b)` is of a `match` that waits on the sum opened by its body, which conversion does not read as the sum",
    ),
    (
        "examples/error.lus",
        Taken::Failing(&[Differs::Said("examples/error.lus", 83, "LUS9003")]),
        "line 83: the checker reads a hole over `bits_of(a)` as an atom, and the term it writes, closed over `a` written by its value, computes it: the rules read another problem than the certificate's",
    ),
    (
        "library/stream.lus",
        Taken::Failing(&[
            Differs::Said("library/stream.lus", 262, "LUS4008"),
            Differs::Said("library/stream.lus", 315, "LUS4008"),
            Differs::Said("library/stream.lus", 462, "LUS2001"),
        ]),
        "lines 262 and 315 say LUS4008: no access of another type at an address of a parameter is told apart, where fact 2 of tokens.md says ranges of two accesses are; line 462 says LUS2001 at the exit of the turn of `copy` where the read into a slice of the buffer gave no byte, not read",
    ),
    (
        "examples/floating.lus",
        Taken::KeptOut,
        "line 180 passes `steps`: a constant's bits wait, and the functions computed on them fall to unary",
    ),
    (
        "examples/lanes.lus",
        Taken::KeptOut,
        "line 124 passes `splits`: a rule of a goal comes back to its goal, which cases split; line 278 passes `steps`, not read",
    ),
];

/// How a run takes a program owed, and its cause, where `OWED` lists it.
pub fn owed(program: &str) -> Option<(Taken, &'static str)> {
    OWED.iter()
        .find(|(name, _, _)| *name == program)
        .map(|&(_, taken, cause)| (taken, cause))
}

/// Whether a run leaves a program out: it is kept out (`Taken::KeptOut`)
/// and no filter of the run is a part of its path.
pub fn kept_out(program: &str, filters: &[String]) -> bool {
    OWED.iter()
        .any(|(name, taken, _)| *name == program && matches!(taken, Taken::KeptOut))
        && !filters
            .iter()
            .any(|filter| program.contains(filter.as_str()))
}

/// The programs under `tests/`, and the files of the library and the
/// examples, whose path holds one of the filters, or all of them with no
/// filter, in the order of their paths.
pub fn programs(filters: &[String]) -> Vec<(String, PathBuf)> {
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
        filters.is_empty() || filters.iter().any(|filter| name.contains(filter.as_str()))
    });
    programs
}

/// Runs a piece of work, and gives the message of its panic where it has
/// one. The caller sets the hook that keeps a panic from being written
/// when it happens.
pub fn caught<T>(work: impl FnOnce() -> T) -> Result<T, String> {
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
pub fn on_large_stack<T: Send>(work: impl FnOnce() -> T + Send) -> T {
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
/// library of its own takes none.
pub fn base(limits: Limits) -> Arc<Base> {
    type Bases = Mutex<Vec<(Limits, Arc<OnceLock<Arc<Base>>>)>>;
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
    let made = cell.get_or_init(|| {
        let start = Instant::now();
        let roots = [(LIBRARY.to_owned(), library())];
        let sources = Sources::load(&roots, &[], &Map::default(), TARGET, available_threads())
            .expect("the library of the tests is read");
        let base = Arc::new(Base::new(&sources, limits).0);
        let said = tunings(Tunings::All, "")
            .into_iter()
            .find(|(tuned, _)| *tuned == limits)
            .map_or("as written", |(_, said)| said);
        COSTS.took(start.elapsed(), format!("the base of the library, {said}"));
        base
    });
    Arc::clone(made)
}

/// Checks the files of a program over the base of the limits given
/// (`base`), and counts each module of the library the run checked
/// itself and reached through its roots (`Costs`), where the program's
/// `std` is the library.
pub fn check_over(program: &Program, limits: Limits, sources: &Sources) -> Report {
    let report = base(limits).check(sources);
    if program
        .roots
        .iter()
        .any(|(root, folder)| root == LIBRARY && *folder == library())
    {
        COSTS.checked(limits, &report);
    }
    report
}

/// Where the cost of a run of the programs went, said at its end so that
/// a cost that grows is seen the day it grows: each module of the
/// library a run checked through its roots, by how many times under each
/// set of limits, and the costliest pieces of work. The count of checks
/// is exact; a time only ranks. Each count is O(1) under a lock, once a
/// module checked.
pub struct Costs {
    /// Each set of limits the run checked under, in the order first met.
    limits: Mutex<Vec<Limits>>,
    /// Each module of `std` a run checked through its roots, by its name,
    /// with how many runs checked it under each set of limits, by its
    /// place in `limits`.
    modules: Mutex<Map<String, Vec<usize>>>,
    /// Each piece of work, named, with how long it took.
    work: Mutex<Vec<(Duration, String)>>,
}

/// The costs of the run of this process.
pub static COSTS: LazyLock<Costs> = LazyLock::new(|| Costs {
    limits: Mutex::default(),
    modules: Mutex::default(),
    work: Mutex::default(),
});

/// How many lines of each list the costs of a run write.
const COSTS_WRITTEN: usize = 12;

impl Costs {
    /// Counts the modules of the library a run within these limits
    /// checked through its roots.
    fn checked(&self, limits: Limits, report: &Report) {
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
        for module in report.reached_checked() {
            if module.starts_with(LIBRARY) && module[LIBRARY.len()..].starts_with('.') {
                let counts = modules.entry(module.clone()).or_default();
                if counts.len() <= at {
                    counts.resize(at + 1, 0);
                }
                counts[at] += 1;
            }
        }
    }

    /// Notes a piece of work and how long it took.
    pub fn took(&self, took: Duration, named: String) {
        let mut work = self.work.lock().expect("no count panics");
        work.push((took, named));
    }

    /// Writes the costs of the run: how many times the modules of the
    /// library were checked, the most checked first, and the costliest
    /// pieces of work, with the time of all of them. Gives each module a
    /// run checked more than once within one set of limits, which a base
    /// keeps once checked (`luminus_cli::Base`): each is a failure.
    pub fn write(&self) -> Vec<String> {
        let counted = self.modules.lock().expect("no count panics");
        let mut modules: Vec<(&String, usize)> = counted
            .iter()
            .map(|(module, counts)| (module, counts.iter().sum()))
            .collect();
        modules.sort_by(|one, other| other.1.cmp(&one.1).then(one.0.cmp(other.0)));
        let checks: usize = modules.iter().map(|(_, count)| *count).sum();
        let limits = self.limits.lock().expect("no count panics").len();
        eprintln!(
            "costs: {checks} checks of {} modules of the library reached through a root, \
             under {limits} sets of limits",
            modules.len()
        );
        for (module, count) in modules.iter().take(COSTS_WRITTEN) {
            eprintln!("  {count:>6}  {module}");
        }
        let mut work = self.work.lock().expect("no count panics");
        work.sort_by_key(|one| std::cmp::Reverse(one.0));
        let all: Duration = work.iter().map(|(took, _)| *took).sum();
        eprintln!(
            "costs: {} pieces of work, {:.0} s on every thread, the costliest:",
            work.len(),
            all.as_secs_f64()
        );
        for (took, named) in work.iter().take(COSTS_WRITTEN) {
            eprintln!("  {:>6.1} s  {named}", took.as_secs_f64());
        }
        counted
            .iter()
            .filter(|(_, counts)| counts.iter().any(|count| *count > 1))
            .map(|(module, counts)| {
                format!(
                    "FAILED {module}\n  checked {} times within one set of limits: a base keeps \
                     a module once checked\n",
                    counts.iter().max().copied().unwrap_or_default()
                )
            })
            .collect()
    }
}

/// One mark, or one diagnostic, as the two are compared: the file, the
/// line, and the code, which tells an error from a warning.
pub type Expected = (PathBuf, u32, Code);

/// The target every program is checked for, on every machine, so that a
/// program says the same wherever it runs.
pub const TARGET: Target = Target::Arm64Apple;

/// The file of a program that says what its folder is to the run.
pub const MAIN: &str = "main.lus";
/// The root every program has, and its folder under `tests/`.
pub const LIBRARY: &str = "std";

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
pub struct Program {
    pub name: String,
    pub roots: Vec<(String, PathBuf)>,
    /// Where each root was listed, where the program lists its roots: the
    /// file and the line of its `//~ ROOT`.
    pub listed: Vec<(PathBuf, u32)>,
    pub paths: Vec<PathBuf>,
    pub files: Vec<PathBuf>,
    /// The path the program is built from, the root module whose `main`
    /// runs, where it is marked `//~ BUILD`.
    pub built: Option<PathBuf>,
}

/// Whether a text marks its file the root module of a build.
fn marks_build(text: &str) -> bool {
    text.lines()
        .any(|line| line.split("//~").skip(1).any(|mark| mark.trim() == BUILD))
}

/// The mark of the root module of a build.
const BUILD: &str = "BUILD";

impl Program {
    pub fn new(name: &str, path: &Path) -> Result<Self, String> {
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
    pub fn sources(&self, texts: &Map<PathBuf, String>) -> Result<Sources, String> {
        let mut sources =
            Sources::load(&self.roots, &self.paths, texts, TARGET, available_threads())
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
pub fn read_text(path: &Path) -> Result<String, String> {
    let bytes = std::fs::read(path).map_err(|error| format!("  {error}\n"))?;
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}

/// A path as the file system names it, so that one file is one key
/// however it was reached.
pub fn real(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| path.to_owned())
}

/// A program and what the compiler says of it.
pub struct Checked<'program> {
    pub program: &'program Program,
    pub sources: Sources,
    pub report: Report,
}

impl<'program> Checked<'program> {
    /// Checks a program once, with the text of a file, by its path as the
    /// file system names it, where it is not the one on disk.
    pub fn once(program: &'program Program, texts: &Map<PathBuf, String>) -> Result<Self, String> {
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
    pub fn new(
        program: &'program Program,
        texts: &Map<PathBuf, String>,
        run: Tunings,
    ) -> Result<Self, String> {
        let checked = Self::once(program, texts)?;
        if program.name.starts_with("syntax/") {
            return Ok(checked);
        }
        for (limits, said) in tunings(run, &program.name) {
            tuning_holds(program, &checked.sources, &checked.report, limits, said)?;
        }
        Ok(checked)
    }

    /// The file and the line a place is marked at: its own, or for a
    /// root, where the program lists it.
    pub fn marked_at(&self, place: Location) -> (PathBuf, u32) {
        let source = self.sources.source(place.file);
        let line = source.line_column(place.start).line;
        if place.file.index() == self.sources.files().len()
            && let Some(listed) = self.program.listed.get(line as usize - 1)
        {
            return (real(&listed.0), listed.1);
        }
        (real(Path::new(source.path)), line)
    }

    pub fn expected(&self, diagnostic: &Diagnostic<Location>) -> Expected {
        let (file, line) = self.marked_at(diagnostic.place);
        (file, line, diagnostic.code)
    }

    /// Writes a diagnostic in its text form, under a failure.
    pub fn write(&self, diagnostic: &Diagnostic<Location>, how: &mut String) {
        write(&self.sources, diagnostic, how);
    }
}

/// Writes a diagnostic of a run in its text form, under a failure.
pub fn write(sources: &Sources, diagnostic: &Diagnostic<Location>, how: &mut String) {
    let mut written = String::new();
    write_text(diagnostic, sources, &mut written);
    for line in written.lines() {
        writeln!(how, "    {line}").unwrap();
    }
}

/// Checks a program again under one tuning, on a thread of the room its
/// stacks are said to have, against the report of its check as written:
/// no answer depends on how a check runs, so the report is the same.
/// Where the tuning runs within a smaller bound, a budget passed may
/// stand for an answer: a bound only refuses.
pub fn tuning_holds(
    program: &Program,
    sources: &Sources,
    report: &Report,
    limits: Limits,
    said: &str,
) -> Result<(), String> {
    let passed = |report: &Report| {
        report
            .diagnostics()
            .iter()
            .filter(|diagnostic| diagnostic.code == Code::BudgetPassed)
            .count()
    };
    // Named after the program: a walk that nests with no guard
    // overflows the thread, and the message names the program.
    let tuned = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name(program.name.clone())
            .stack_size(limits.tuning.stacks.room)
            .spawn_scoped(scope, || check_over(program, limits, sources))
            .expect("a thread starts")
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    });
    if limits.steps < Limits::default().steps && passed(&tuned) > passed(report) {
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
pub struct Mark {
    pub at: Expected,
    pub data: Vec<(String, String)>,
}

impl Mark {
    /// Whether each field the mark names is a field of the diagnostic's
    /// `data` whose value writes the text marked. A field the mark does
    /// not name is not compared.
    pub fn holds(&self, diagnostic: &Diagnostic<Location>) -> bool {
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
pub fn marks(file: &Path, text: &str) -> Result<Vec<Mark>, String> {
    let mut marks = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let number = index as u32 + 1;
        for mark in line.split("//~").skip(1) {
            // A root the program lists, a build, and a rule the program
            // is for are no marks of what is reported.
            if mark.trim_start().starts_with("ROOT ")
                || mark.trim_start().starts_with("RULE ")
                || mark.trim() == BUILD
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

pub fn severity_word(severity: Severity) -> &'static str {
    match severity {
        Severity::Error => "ERROR",
        Severity::Warning => "WARNING",
    }
}

/// Which tunings a run checks a program again under.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Tunings {
    /// The run before each commit: every tuning, but a collection at
    /// every turn only on the programs about computing.
    Commit,
    /// Every tuning on every program: the run that closes a phase.
    All,
}

impl Tunings {
    /// The tunings a run asks for among its arguments, which it takes
    /// out: `tunings=all`, or none for those of a commit.
    pub fn take(arguments: &mut Vec<String>) -> Self {
        let before = arguments.len();
        arguments.retain(|argument| argument != "tunings=all");
        if arguments.len() < before {
            Self::All
        } else {
            Self::Commit
        }
    }
}

/// Whether a program is about how the machine computes: those are the
/// programs a run before a commit checks with a collection at every
/// turn. That check costs a collection for each turn of the machine,
/// each what the check holds then, so the programs that run the
/// machine the most at the least cost take it
/// at every commit, and the run that closes a phase takes it on all.
fn about_computing(program: &str) -> bool {
    ["computation/", "loops/"]
        .iter()
        .any(|folder| program.starts_with(folder))
}

/// The limits a program is checked under beside the default, each with
/// how a failure says it: every field of `Tuning` and of `Shortcuts` at
/// its extremes. `Tuning` is destructured with no rest, so a field added
/// does not compile until it is run here. A file of the library or an
/// example is tuned only in the run that closes a phase: a definition of
/// the library that passes a budget runs it out at each tuning, about a
/// minute each.
pub fn tunings(run: Tunings, program: &str) -> Vec<(Limits, &'static str)> {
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
                called: _,
            },
        stacks: Stacks { room: _, first: _ },
        woken: _,
        replayed: _,
    } = Tuning::default();
    let tuned = |tuning| Limits {
        tuning,
        ..Limits::default()
    };
    let often = |during| Tuning {
        collection: Collection { during, after: 0 },
        ..Tuning::default()
    };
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
        woken: Woken::LastFirst,
        replayed: Replayed::AtEachStatement,
    };
    let mut tunings = Vec::new();
    if run == Tunings::Commit && beside(program) {
        return tunings;
    }
    // A collection at every turn of the machine, and at every turn it
    // may run at where a run wrote an older cell several times between
    // two: no rule holds a value a collection moves.
    if run == Tunings::All || about_computing(program) {
        tunings.push((tuned(often(0)), "where collections run at every turn"));
    }
    tunings.extend([
        (tuned(often(1)), "where collections run often"),
        // What a solution woke is taken up the first woken first: an
        // answer that follows the order in which unknowns are solved
        // differs here.
        (
            tuned(Tuning {
                woken: Woken::FirstFirst,
                ..Tuning::default()
            }),
            "where what a solution wakes is taken up the first woken first",
        ),
        // ... and only when the statement around it ends: a rule that
        // meets an unknown waits for it, and none is spared by a wake
        // taken up early.
        (
            tuned(Tuning {
                woken: Woken::AtStatementEnd,
                ..Tuning::default()
            }),
            "where what a solution wakes is held to the end of its statement",
        ),
        // The count replayed once each definition is whole, not over each
        // statement as it is finished: the engine reads the same events
        // in the same order.
        (
            tuned(Tuning {
                replayed: Replayed::Whole,
                ..Tuning::default()
            }),
            "where the count is replayed once each definition is whole",
        ),
        // No shortcut, no collection, and the walks on the smallest
        // stacks, crossing to another often.
        (
            tuned(plain),
            "with no shortcut, no collection and the smallest stacks",
        ),
        // A function computed in binary that has a definition answers by
        // it: on the numbers the programs write, in more steps than a
        // test waits for, so within a smaller bound. The programs that
        // pass it pass 2^22 steps too, so a greater one would only be
        // paid for in steps that are then not compared.
        (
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
        ),
    ]);
    tunings
}
