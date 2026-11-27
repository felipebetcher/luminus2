//! A run of the command: its arguments in, what it writes and its exit
//! status out.
//!
//! Time: reading the arguments, O(the arguments), and the run they ask
//! for (`check.rs`).

use std::io::Write;
use std::sync::Arc;

use std::path::PathBuf;

use luminus_diagnostics::{
    Code, Severity, Sources as _, write_json, write_json_string, write_text,
};

use crate::arguments::{self, Check, Command, Format, USAGE};
use crate::{Base, Checked, Ended, ReadError, Records, Sources, available_threads, fix};
use luminus_structures::Map;

/// The run has no error.
const PASSED: u8 = 0;
/// The files have an error.
const FAILED: u8 = 1;
/// The command was used wrongly, or a file could not be read.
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
            let records = records(&arguments, errors);
            let (report, dumped) = crate::check::dump_core(&sources, arguments.limits, records);
            written.push_str(&dumped);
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
            let records = records(&arguments, errors);
            let (sources, report) = if arguments.fix {
                match fixed(&arguments, sources, records, errors) {
                    Ok(Checked { sources, report }) => (sources, report),
                    Err(status) => return status,
                }
            } else {
                let report = Base::none(arguments.limits, records).check(&sources);
                (sources, report)
            };
            for (index, diagnostic) in report.diagnostics().iter().enumerate() {
                match arguments.format {
                    Format::Text => {
                        if index > 0 {
                            written.push('\n');
                        }
                        write_text(diagnostic, &sources, &mut written);
                    }
                    Format::Json => {
                        write_json(diagnostic, &sources, &mut written);
                        written.push('\n');
                    }
                }
            }
            for left in report.not_checked() {
                match arguments.format {
                    Format::Text => {
                        let verb = if left.imports { "imports" } else { "mentions" };
                        written.push_str(&format!(
                            "not checked: {} ({verb} {})\n",
                            left.name, left.because
                        ));
                    }
                    Format::Json => {
                        written.push_str("{\"not_checked\": ");
                        write_json_string(&left.name, &mut written);
                        written.push_str(", \"because\": ");
                        write_json_string(&left.because, &mut written);
                        written.push_str("}\n");
                    }
                }
            }
            if report.fails(arguments.deny_warnings) {
                FAILED
            } else {
                PASSED
            }
        }
    };
    let _ = output.write_all(written.as_bytes());
    status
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
fn fixed(
    arguments: &Check,
    sources: Sources,
    records: Option<Arc<Records>>,
    errors: &mut dyn Write,
) -> Result<Checked, u8> {
    let (base, report) = Base::new(&sources, arguments.limits, records);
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

/// The records the arguments name, where they can be opened: a store
/// that cannot be is said, and the run keeps no record.
fn records(arguments: &Check, errors: &mut dyn Write) -> Option<Arc<Records>> {
    let folder = arguments.records.as_ref()?;
    match Records::open(folder) {
        Ok(records) => Some(Arc::new(records)),
        Err(unopened) => {
            let _ = writeln!(
                errors,
                "luminus: the records at {} cannot be kept ({unopened:?}); the run keeps none",
                folder.display()
            );
            None
        }
    }
}
