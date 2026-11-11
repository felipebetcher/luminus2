//! The runner of the tests: every `.lus` file under `tests/` is a program,
//! or a file of one, and the marks on its lines say what the compiler
//! must say of it (`tests/CLAUDE.md`).
//!
//! ```text
//! cargo test -p luminus_cli --test programs -- [FILTER]...
//! ```
//!
//! A filter is a part of a path under `tests/`, so it names one program or
//! one folder; with none, every program runs.
//!
//! A program is one file, or a folder that holds a `main.lus`: a program
//! of several files. The roots of a folder are its folders, each under
//! its own name, or exactly those its `main.lus` lists as `//~ ROOT
//! name=path`; the files that stand in the folder itself are the paths
//! of the run. Every program has the root `std` at `tests/std`, unless
//! its folder has its own or lists its roots.
//!
//! The compiler is called as a library, in this process: no process is
//! started for a program and no output is parsed, so a program costs what
//! checking it costs. The programs run on every thread of the machine,
//! each taking the next from a shared counter (`in_parallel`), as lit and
//! compiletest do with processes. A panic of the compiler is caught and
//! is the failure of its program, as in compiletest's executor. The whole
//! run is O(the bytes of the programs chosen) over the threads, and holds
//! the programs being checked and one line for each that failed.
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

use std::collections::HashMap;
use std::fmt::Write;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use luminus_cli::{
    Report, Sources, available_threads, check, check_syntax, check_within, in_parallel,
};
use luminus_diagnostics::{
    Code, Diagnostic, FixRound, Location, Severity, Sources as _, write_text,
};
use luminus_kernel::{Collection, Limits};

/// One mark, or one diagnostic, as the two are compared: the file, the
/// line, and the code, which tells an error from a warning.
type Expected = (PathBuf, u32, Code);

/// The file of a program that says what its folder is to the run.
const MAIN: &str = "main.lus";
/// The root every program has, and its folder under `tests/`.
const LIBRARY: &str = "std";

fn main() -> ExitCode {
    let filters: Vec<String> = std::env::args().skip(1).collect();
    if let Some(option) = filters.iter().find(|filter| filter.starts_with('-')) {
        eprintln!("unknown option `{option}`: an argument is a part of the path of a program");
        return ExitCode::from(2);
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../tests");
    let mut programs = Vec::new();
    collect(&root, "", &mut programs);
    programs.sort();
    programs.retain(|(name, _)| {
        filters.is_empty() || filters.iter().any(|filter| name.contains(filter.as_str()))
    });
    if programs.is_empty() {
        eprintln!("no program under tests/ matches");
        return ExitCode::FAILURE;
    }

    // A panic is written with its program, not when it happens.
    std::panic::set_hook(Box::new(|_| {}));
    let outcomes = in_parallel(&programs, available_threads(), |(name, path)| {
        catch_unwind(AssertUnwindSafe(|| run(name, path))).unwrap_or_else(|panic| {
            let message = panic
                .downcast_ref::<&str>()
                .map(|message| (*message).to_owned())
                .or_else(|| panic.downcast_ref::<String>().cloned())
                .unwrap_or_default();
            Err(format!("  the compiler panicked: {message}\n"))
        })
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

/// Adds every program under a directory, with its path under `tests/`:
/// a `.lus` file, or a folder that holds a `main.lus`. The folder of the
/// library the programs share holds no program.
fn collect(directory: &Path, under: &str, programs: &mut Vec<(String, PathBuf)>) {
    let entries = std::fs::read_dir(directory)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", directory.display()));
    for entry in entries {
        let path = entry.expect("an entry of a directory").path();
        let name = path.file_name().expect("an entry has a name");
        let name = format!("{under}{}", name.to_string_lossy());
        if path.is_dir() {
            if under.is_empty() && name == LIBRARY {
                continue;
            }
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
struct Program {
    name: String,
    roots: Vec<(String, PathBuf)>,
    /// Where each root was listed, where the program lists its roots: the
    /// file and the line of its `//~ ROOT`.
    listed: Vec<(PathBuf, u32)>,
    paths: Vec<PathBuf>,
    files: Vec<PathBuf>,
}

impl Program {
    fn new(name: &str, path: &Path) -> Result<Self, String> {
        let library = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../tests")
            .join(LIBRARY);
        if !path.is_dir() {
            return Ok(Self {
                name: name.to_owned(),
                roots: vec![(LIBRARY.to_owned(), library)],
                listed: Vec::new(),
                paths: vec![path.to_owned()],
                files: vec![path.to_owned()],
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
        let text = std::fs::read_to_string(&main).map_err(|error| format!("  {error}\n"))?;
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
        })
    }
}

/// A path as the file system names it, so that one file is one key
/// however it was reached.
fn real(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| path.to_owned())
}

/// Runs one program, and says how it failed where it did.
fn run(name: &str, path: &Path) -> Result<(), String> {
    let program = Program::new(name, path)?;
    let mut marks = Vec::new();
    for file in &program.files {
        let text = std::fs::read_to_string(file).map_err(|error| format!("  {error}\n"))?;
        marks.extend(self::marks(&real(file), &text)?);
    }
    let checked = Checked::new(&program, HashMap::new())?;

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

    fixes_hold(&program, &checked, &mut how)?;
    if how.is_empty() { Ok(()) } else { Err(how) }
}

/// A program and what the compiler says of it.
struct Checked<'program> {
    program: &'program Program,
    sources: Sources,
    report: Report,
}

impl<'program> Checked<'program> {
    /// Checks a program, with the text of a file, by its path as the file
    /// system names it, where it is not the one on disk.
    fn new(program: &'program Program, texts: HashMap<PathBuf, String>) -> Result<Self, String> {
        let failed = |error| format!("  {error}\n");
        // A program of `syntax/` is about what the parser says of it.
        let (sources, report) = if program.name.starts_with("syntax/") {
            let path = &program.paths[0];
            let text = match texts.get(&real(path)) {
                Some(text) => text.clone(),
                None => std::fs::read_to_string(path).map_err(|error| format!("  {error}\n"))?,
            };
            let named = path.to_string_lossy().into_owned();
            let sources = Sources::from_texts(vec![(named, text)]).map_err(failed)?;
            let report = check_syntax(&sources);
            (sources, report)
        } else {
            let sources =
                Sources::load(&program.roots, &program.paths, &texts, 1).map_err(failed)?;
            let report = check(&sources);
            // No rule holds a value that a collection moves: the report
            // is the same with one at every turn of the machine, and
            // with one at every turn it may run at, where a run wrote
            // an older cell several times between two.
            for during in [0, 1] {
                let often = Limits {
                    collection: Collection { during, after: 0 },
                    ..Limits::default()
                };
                let collected = check_within(&sources, often);
                if collected.diagnostics() != report.diagnostics()
                    || collected.not_checked() != report.not_checked()
                {
                    return Err(
                        "  the report differs where collections run more often\n".to_owned()
                    );
                }
            }
            (sources, report)
        };
        Ok(Self {
            program,
            sources,
            report,
        })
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

    fn expected(&self, diagnostic: &Diagnostic<Location>) -> Expected {
        let (file, line) = self.marked_at(diagnostic.place);
        (file, line, diagnostic.code)
    }

    /// Writes a diagnostic in its text form, under a failure.
    fn write(&self, diagnostic: &Diagnostic<Location>, how: &mut String) {
        let mut written = String::new();
        write_text(diagnostic, &self.sources, &mut written);
        for line in written.lines() {
            writeln!(how, "    {line}").unwrap();
        }
    }
}

/// The marks of a program: each `//~ ERROR LUS0001` or `//~ WARNING
/// LUS2053` of a line, with its line. A mark is read from the text of the
/// line, whatever the tokens are, and several may stand on one line.
fn marks(file: &Path, text: &str) -> Result<Vec<Expected>, String> {
    let mut marks = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let number = index as u32 + 1;
        for mark in line.split("//~").skip(1) {
            let mut words = mark.split_whitespace();
            // A root the program lists is no mark.
            if mark.trim_start().starts_with("ROOT ") {
                continue;
            }
            let severity = match words.next() {
                Some("ERROR") => Some(Severity::Error),
                Some("WARNING") => Some(Severity::Warning),
                _ => None,
            };
            let code = words.next().and_then(|word| word.parse::<Code>().ok());
            match (severity, code, words.next()) {
                (Some(severity), Some(code), None) if code.severity() == severity => {
                    marks.push((file.to_owned(), number, code));
                }
                (Some(_), Some(code), None) => {
                    let word = severity_word(code.severity());
                    return Err(format!(
                        "  line {number}: {code} is marked `//~ {word} {code}`\n"
                    ));
                }
                _ => {
                    return Err(format!(
                        "  line {number}: a mark is `//~ ERROR LUS0001` or `//~ WARNING \
                         LUS2053`, with a code the compiler has and nothing after it\n"
                    ));
                }
            }
        }
    }
    Ok(marks)
}

fn severity_word(severity: Severity) -> &'static str {
    match severity {
        Severity::Error => "ERROR",
        Severity::Warning => "WARNING",
    }
}

/// Applies one round of the fixes of a program and checks it again. What
/// the new check reports may be what was not fixed, where the round moved
/// it to, and a new diagnostic that has a fix of its own. Anything else is
/// written to `how`: a fix that left its diagnostic, or a round that
/// brought an error with no fix, which `--fix` would take back.
fn fixes_hold(program: &Program, before: &Checked<'_>, how: &mut String) -> Result<(), String> {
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
    let after = Checked::new(program, texts)?;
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
