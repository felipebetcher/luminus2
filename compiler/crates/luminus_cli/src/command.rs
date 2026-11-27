//! A run of the command: its arguments in, what it writes and its exit
//! status out.
//!
//! Time: reading the arguments, O(the arguments), and the run they ask
//! for (`check.rs`).

use std::io::Write;
use std::sync::Arc;

use luminus_diagnostics::{Code, Severity, write_json, write_json_string, write_text};

use crate::arguments::{self, Check, Command, Format, USAGE};
use crate::{Base, Records, Sources, available_threads};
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
            let texts = Map::default();
            let threads = available_threads();
            let loaded = Sources::load(&arguments.roots, &arguments.paths, &texts, threads);
            let sources = match loaded {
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
            let texts = Map::default();
            let threads = available_threads();
            let loaded = Sources::load(&arguments.roots, &arguments.paths, &texts, threads);
            let sources = match loaded {
                Ok(sources) => sources,
                Err(error) => {
                    let _ = writeln!(errors, "luminus: {error}");
                    return WRONG_USE;
                }
            };
            let records = records(&arguments, errors);
            let report = Base::none(arguments.limits, records).check(&sources);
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
