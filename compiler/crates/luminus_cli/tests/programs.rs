//! The runner of the tests: every `.lus` file under `tests/` is a program,
//! and the marks on its lines say what the compiler must say of it
//! (`tests/CLAUDE.md`).
//!
//! ```text
//! cargo test -p luminus_cli --test programs -- [FILTER]...
//! ```
//!
//! A filter is a part of a path under `tests/`, so it names one program or
//! one folder; with none, every program runs.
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
//! - what the compiler reports is exactly what the marks say, by line,
//!   code and whether it is an error or a warning, counted: a program with
//!   no mark is accepted with nothing reported;
//! - where a diagnostic has a fix, a round of fixes is applied and the
//!   program checked again, and the fix holds as `luminus check --fix`
//!   asks (`language/errors.md`, Fixes): what was fixed is gone, and the
//!   round brings no error that has no fix.
//!
//! Only the programs that fail are written, each with what was expected
//! and with the whole text of a diagnostic nobody marked.

use std::fmt::Write;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use luminus_cli::{Report, Sources, available_threads, check, check_syntax, in_parallel};
use luminus_diagnostics::{Code, Diagnostic, File, FixRound, Location, Severity, write_text};
use luminus_structures::Lines;

/// One mark, or one diagnostic, as the two are compared: the line, and the
/// code, which tells an error from a warning.
type Expected = (u32, Code);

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

/// Adds every `.lus` file under a directory, with its path under `tests/`.
fn collect(directory: &Path, under: &str, programs: &mut Vec<(String, PathBuf)>) {
    let entries = std::fs::read_dir(directory)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", directory.display()));
    for entry in entries {
        let path = entry.expect("an entry of a directory").path();
        let name = path.file_name().expect("an entry has a name");
        let name = format!("{under}{}", name.to_string_lossy());
        if path.is_dir() {
            collect(&path, &format!("{name}/"), programs);
        } else if name.ends_with(".lus") {
            programs.push((name, path));
        }
    }
}

/// Runs one program, and says how it failed where it did.
fn run(name: &str, path: &Path) -> Result<(), String> {
    let text = std::fs::read_to_string(path).map_err(|error| format!("  {error}\n"))?;
    let mut marks = marks(&text)?;
    let checked = Checked::new(name, text.clone())?;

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
    for (line, code) in marks {
        let word = severity_word(code.severity());
        writeln!(
            how,
            "  line {line}: marked {word} {code}, and it is not reported"
        )
        .unwrap();
    }
    for diagnostic in unmarked {
        how.push_str("  reported and not marked:\n");
        checked.write(diagnostic, &mut how);
    }

    fixes_hold(name, &text, &checked, &mut how)?;
    if how.is_empty() { Ok(()) } else { Err(how) }
}

/// A program and what the compiler says of it.
struct Checked {
    sources: Sources,
    report: Report,
    lines: Lines,
}

impl Checked {
    fn new(name: &str, text: String) -> Result<Self, String> {
        let lines = Lines::new(&text);
        let sources = Sources::from_texts(vec![(name.to_owned(), text)])
            .map_err(|error| format!("  {error}\n"))?;
        // A program of `syntax/` is about what the parser says of it.
        let report = if name.starts_with("syntax/") {
            check_syntax(&sources)
        } else {
            check(&sources)
        };
        Ok(Self {
            sources,
            report,
            lines,
        })
    }

    fn expected(&self, diagnostic: &Diagnostic<Location>) -> Expected {
        let line = self.lines.line_column(diagnostic.place.start).line;
        (line, diagnostic.code)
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
fn marks(text: &str) -> Result<Vec<Expected>, String> {
    let mut marks = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let number = index as u32 + 1;
        for mark in line.split("//~").skip(1) {
            let mut words = mark.split_whitespace();
            let severity = match words.next() {
                Some("ERROR") => Some(Severity::Error),
                Some("WARNING") => Some(Severity::Warning),
                _ => None,
            };
            let code = words.next().and_then(|word| word.parse::<Code>().ok());
            match (severity, code, words.next()) {
                (Some(severity), Some(code), None) if code.severity() == severity => {
                    marks.push((number, code));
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
fn fixes_hold(name: &str, text: &str, before: &Checked, how: &mut String) -> Result<(), String> {
    let diagnostics = before.report.diagnostics();
    let round = FixRound::choose(diagnostics);
    let file = File::from_index(0);
    if round.files().next().is_none() {
        return Ok(());
    }
    let after = Checked::new(name, round.apply(file, text))?;
    let moved = |diagnostic: &Diagnostic<Location>| {
        (round.moved(file, diagnostic.place.start), diagnostic.code)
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
        let found = (diagnostic.place.start, diagnostic.code);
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
