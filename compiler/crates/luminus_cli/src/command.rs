//! A run of the command: its arguments in, what it writes and its exit
//! status out.
//!
//! Time: reading the arguments, O(the arguments), and the run they ask
//! for (`check.rs`).

use std::io::Write;
use std::path::PathBuf;

use luminus_diagnostics::{
    Code, Severity, Sources as _, write_json, write_json_string, write_text,
};

use crate::arguments::{self, Check, Command, Format, USAGE};
use crate::{
    Base, Checked, ClangFailed, Ended, NotBuilt, ReadError, Report, Sources, available_threads, fix,
};
use luminus_backend::code::text_of_program;
use luminus_structures::Map;

/// The run has no error.
// tidy(constant): the exit statuses of the program
const PASSED: u8 = 0;
/// The files have an error.
const FAILED: u8 = 1;
/// The command was used wrongly, a file could not be read, or `clang`
/// could not be run.
const WRONG_USE: u8 = 2;

/// Runs the command of `arguments`, which are those after the name of the
/// program, and gives its exit status. What the command reports goes to
/// `output`, and what went wrong with the run itself to `errors`. A write
/// that fails, as to a closed pipe, is not reported: nobody reads it.
pub fn run(arguments: &[String], output: &mut dyn Write, errors: &mut dyn Write) -> u8 {
    let command = match arguments::read(arguments) {
        Ok(command) => command,
        Err(wrong) => {
            let _ = write!(errors, "luminus: {}\n{USAGE}", wrong.0);
            return WRONG_USE;
        }
    };
    let mut written = String::new();
    let status = match command {
        Command::Codes => {
            for code in Code::all() {
                let warning = match code.severity() {
                    Severity::Error => "",
                    Severity::Warning => "warning: ",
                };
                let rules = code.rules().join(", ");
                written.push_str(&format!("{code}  {warning}{}  ({rules})\n", code.title()));
            }
            PASSED
        }
        Command::DumpCore(arguments) => {
            let sources = match load(&arguments, &Map::default()) {
                Ok(sources) => sources,
                Err(error) => {
                    let _ = writeln!(errors, "luminus: {error}");
                    return WRONG_USE;
                }
            };
            let (report, dumped) = crate::check::dump_core(&sources, arguments.limits);
            written.push_str(&dumped);
            for diagnostic in report.diagnostics() {
                let mut text = String::new();
                write_text(diagnostic, &sources, &mut text);
                let _ = write!(errors, "{text}");
            }
            if report.fails(false) { FAILED } else { PASSED }
        }
        Command::DumpCopies(arguments) => {
            let mut sources = match load(&arguments, &Map::default()) {
                Ok(sources) => sources,
                Err(error) => {
                    let _ = writeln!(errors, "luminus: {error}");
                    return WRONG_USE;
                }
            };
            if !arguments.paths.iter().all(|root| sources.build(root)) {
                let _ = writeln!(
                    errors,
                    "luminus: `dump copies` takes a file, the root module"
                );
                return WRONG_USE;
            }
            let (report, dumped) = crate::check::dump_copies(&sources, arguments.limits);
            written.push_str(&dumped.unwrap_or_default());
            for diagnostic in report.diagnostics() {
                let mut text = String::new();
                write_text(diagnostic, &sources, &mut text);
                let _ = write!(errors, "{text}");
            }
            if report.fails(false) { FAILED } else { PASSED }
        }
        Command::Check(arguments) => {
            let sources = match load(&arguments, &Map::default()) {
                Ok(sources) => sources,
                Err(error) => {
                    let _ = writeln!(errors, "luminus: {error}");
                    return WRONG_USE;
                }
            };
            let (sources, report) = if arguments.fix {
                match fixed(&arguments, sources, errors) {
                    Ok(Checked { sources, report }) => (sources, report),
                    Err(status) => return status,
                }
            } else {
                let report = Base::none(arguments.limits).check(&sources);
                (sources, report)
            };
            write_report(&report, &sources, arguments.format, &mut written);
            if report.fails(arguments.deny_warnings) {
                FAILED
            } else {
                PASSED
            }
        }
        Command::Build(arguments) => {
            let (sources, report) = match checked_build(&arguments, "build", errors) {
                Ok(checked) => checked,
                Err(status) => return status,
            };
            write_report(&report, &sources, arguments.format, &mut written);
            if report.fails(arguments.deny_warnings) {
                FAILED
            } else {
                built(&arguments, &report, &sources, &mut written, errors)
            }
        }
        Command::Run(arguments) => {
            let (sources, report) = match checked_build(&arguments, "run", errors) {
                Ok(checked) => checked,
                Err(status) => return status,
            };
            write_report(&report, &sources, arguments.format, &mut written);
            if report.fails(arguments.deny_warnings) {
                FAILED
            } else {
                ran(&arguments, &report, &sources, &mut written, errors)
            }
        }
        Command::DumpCode(arguments) => {
            let (sources, report) = match checked_build(&arguments, "dump code", errors) {
                Ok(checked) => checked,
                Err(status) => return status,
            };
            write_report(&report, &sources, arguments.format, &mut written);
            if report.fails(false) {
                FAILED
            } else {
                match crate::build::code(&report) {
                    Ok(program) => {
                        written.push_str(&text_of_program(&program));
                        PASSED
                    }
                    Err(not) => not_built(not, &sources, arguments.format, &mut written, errors),
                }
            }
        }
    };
    let _ = output.write_all(written.as_bytes());
    status
}

/// The files of a command over one root module, checked as a build, or
/// the exit status where they cannot be read or the path is no file.
fn checked_build(
    arguments: &Check,
    command: &str,
    errors: &mut dyn Write,
) -> Result<(Sources, Report), u8> {
    let mut sources = match load(arguments, &Map::default()) {
        Ok(sources) => sources,
        Err(error) => {
            let _ = writeln!(errors, "luminus: {error}");
            return Err(WRONG_USE);
        }
    };
    if !arguments.paths.iter().all(|root| sources.build(root)) {
        let _ = writeln!(errors, "luminus: `{command}` takes a file, the root module");
        return Err(WRONG_USE);
    }
    let report = Base::none(arguments.limits).check(&sources);
    Ok((sources, report))
}

/// Writes why a build made no program, and gives the exit status.
fn not_built(
    not: NotBuilt,
    sources: &Sources,
    format: Format,
    written: &mut String,
    errors: &mut dyn Write,
) -> u8 {
    match not {
        NotBuilt::NoBuild => {
            let _ = writeln!(errors, "luminus: the build holds no copy of `main`");
            FAILED
        }
        NotBuilt::Stopped(diagnostic) => {
            match format {
                Format::Text => write_text(&diagnostic, sources, written),
                Format::Json => {
                    write_json(&diagnostic, sources, written);
                    written.push('\n');
                }
            }
            FAILED
        }
        NotBuilt::Clang(failed @ (ClangFailed::Missing(_) | ClangFailed::Old(_))) => {
            let _ = writeln!(errors, "luminus: {failed}");
            WRONG_USE
        }
        NotBuilt::Clang(failed @ ClangFailed::Refused(_)) => {
            let _ = writeln!(errors, "luminus: {failed}");
            FAILED
        }
    }
}

/// `build` of a checked build: the program, or its LLVM text with
/// `--emit-ir`, at `-o` or else at the name of the file without its
/// extension, in the folder the command runs in.
fn built(
    arguments: &Check,
    report: &Report,
    sources: &Sources,
    written: &mut String,
    errors: &mut dyn Write,
) -> u8 {
    let name = arguments.paths[0]
        .file_stem()
        .map_or_else(|| PathBuf::from("main"), PathBuf::from);
    if !arguments.emit_ir {
        let path = arguments.output.clone().unwrap_or(name);
        return match crate::executable(
            report,
            (arguments.target, arguments.facts),
            &path,
            &arguments.linked,
        ) {
            Ok(()) => PASSED,
            Err(not) => not_built(not, sources, arguments.format, written, errors),
        };
    }
    let path = arguments
        .output
        .clone()
        .unwrap_or_else(|| name.with_extension("ll"));
    let text = match crate::build::text(report, (arguments.target, arguments.facts)) {
        Ok(text) => text,
        Err(not) => return not_built(not, sources, arguments.format, written, errors),
    };
    match std::fs::write(&path, text) {
        Ok(()) => PASSED,
        Err(error) => {
            let _ = writeln!(errors, "luminus: cannot write {}: {error}", path.display());
            WRONG_USE
        }
    }
}

/// `run` of a checked build: the program made in the folder of temporary
/// files, under a name of its own, run, and removed; what it writes is the run's, and its exit
/// status too.
fn ran(
    arguments: &Check,
    report: &Report,
    sources: &Sources,
    written: &mut String,
    errors: &mut dyn Write,
) -> u8 {
    // One path for each run, since one process may run several at once,
    // as the tests of the command do on their threads.
    static RUNS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let run = RUNS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!("luminus-run-{}-{run}", std::process::id()));
    if let Err(not) = crate::executable(
        report,
        (arguments.target, arguments.facts),
        &path,
        &arguments.linked,
    ) {
        return not_built(not, sources, arguments.format, written, errors);
    }
    let finished = std::process::Command::new(&path).output();
    let _ = std::fs::remove_file(&path);
    let finished = match finished {
        Ok(finished) => finished,
        Err(error) => {
            let _ = writeln!(errors, "luminus: the program did not start: {error}");
            return FAILED;
        }
    };
    written.push_str(&String::from_utf8_lossy(&finished.stdout));
    let _ = errors.write_all(&finished.stderr);
    match finished.status.code() {
        Some(code) => u8::try_from(code & 0xFF).unwrap_or(FAILED),
        None => {
            let _ = writeln!(errors, "luminus: the program was ended by a signal");
            FAILED
        }
    }
}

/// Writes what a check reports in the form asked: each diagnostic, then
/// each file not checked with why.
fn write_report(report: &Report, sources: &Sources, format: Format, written: &mut String) {
    for (index, diagnostic) in report.diagnostics().iter().enumerate() {
        match format {
            Format::Text => {
                if index > 0 {
                    written.push('\n');
                }
                write_text(diagnostic, sources, written);
            }
            Format::Json => {
                write_json(diagnostic, sources, written);
                written.push('\n');
            }
        }
    }
    for left in report.not_checked() {
        match format {
            Format::Text => {
                let verb = if left.imports { "imports" } else { "mentions" };
                written.push_str(&format!(
                    "not checked: {} ({verb} {})\n",
                    left.name, left.because
                ));
            }
            Format::Json => {
                written.push_str("{\"not_checked\": ");
                write_json_string(&left.name, written);
                written.push_str(", \"because\": ");
                write_json_string(&left.because, written);
                written.push_str("}\n");
            }
        }
    }
}

/// The files of the run the arguments name, with the text of a file, by
/// where the file system holds it, where it is not the one on disk.
fn load(arguments: &Check, texts: &Map<PathBuf, String>) -> Result<Sources, ReadError> {
    Sources::load(
        &arguments.roots,
        &arguments.paths,
        texts,
        arguments.target,
        available_threads(),
    )
}

/// Applies the fixes of the run in rounds, each checked over a base of
/// the first check, and writes the files they changed: the check of
/// what was written, or the exit status where it could not be done.
/// Where the rounds stopped for a cause other than having no fix left,
/// the run says it.
fn fixed(arguments: &Check, sources: Sources, errors: &mut dyn Write) -> Result<Checked, u8> {
    let (base, report) = Base::new(&sources, arguments.limits);
    let first = Checked { sources, report };
    let rounds = fix(first, arguments.rounds, |texts| {
        let sources = load(arguments, texts)?;
        let report = base.check(&sources);
        Ok::<_, ReadError>(Checked { sources, report })
    });
    let fixed = match rounds {
        Ok(fixed) => fixed,
        Err(error) => {
            let _ = writeln!(errors, "luminus: {error}");
            return Err(WRONG_USE);
        }
    };
    if let Err((path, error)) = crate::fix::write(&fixed.texts) {
        let _ = writeln!(errors, "luminus: cannot write {}: {error}", path.display());
        return Err(WRONG_USE);
    }
    let _ = writeln!(
        errors,
        "luminus: the fixes: {} fixed, {} rounds, {} files written",
        fixed.fixed,
        fixed.rounds,
        fixed.texts.len()
    );
    match &fixed.ended {
        Ended::Done => {}
        Ended::TakenBack(brought) => {
            let _ = writeln!(
                errors,
                "luminus: the next round brought an error with no fix, so it was taken back \
                 and the fixes stop:"
            );
            for diagnostic in brought {
                let _ = write!(errors, "{diagnostic}");
            }
        }
        Ended::Unheld(left) => {
            let diagnostics = fixed.last.report.diagnostics();
            for index in left {
                let place = diagnostics[*index].place;
                let source = fixed.last.sources.source(place.file);
                let at = source.line_column(place.start);
                let _ = writeln!(
                    errors,
                    "luminus: the fix of {} at {}:{} leaves it where it was, a fault of the \
                     compiler; the fixes stop",
                    diagnostics[*index].code, source.path, at.line
                );
            }
        }
        Ended::Budget => {
            let _ = writeln!(
                errors,
                "luminus: the fixes stopped at the budget of {} rounds",
                arguments.rounds
            );
        }
    }
    Ok(fixed.last)
}
