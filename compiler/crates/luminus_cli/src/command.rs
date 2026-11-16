//! A run of the command: its arguments in, what it writes and its exit
//! status out.

use std::io::Write;

use luminus_diagnostics::{Code, Severity, write_json, write_json_string, write_text};

use crate::arguments::{self, Command, Format, USAGE};
use crate::{Sources, available_threads, check_within};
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
        Command::Rules => {
            for (extension, question, about, name) in luminus_kernel::native_rules() {
                written.push_str(&format!("{extension:8} {question:13} {about:22} {name}\n"));
            }
            for conflict in luminus_kernel::rule_conflicts() {
                written.push_str(&format!("CONFLICT {conflict}\n"));
            }
            PASSED
        }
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
            let (report, dumped) = crate::check::dump_core(&sources, arguments.limits);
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
            let report = check_within(&sources, arguments.limits);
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
