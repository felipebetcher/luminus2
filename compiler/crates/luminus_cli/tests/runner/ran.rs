//! The programs that run: a program marked `//~ RUN` is built for this
//! machine, run, and held to what its marks say it prints and the status
//! it exits with (`tests/CLAUDE.md`, Programs that run). The marks follow
//! Go's tests marked `// run` (`src/cmd/internal/testdir`): the program
//! must exit with its status, 0 where `status=N` gives none, and write
//! exactly its lines to standard output, none where it marks none. The
//! lines are marks in the program, as its errors are, where Go keeps them
//! in a file beside it.
//!
//! The program is made by `clang` under the folder of temporary files of
//! the tests (`CARGO_TARGET_TMPDIR`). Its check as written serves where
//! this machine is the target every program is checked for; on another,
//! the program is checked again for this one. A machine that is no target
//! runs no program.
//!
//! Time: a build and a run of each program marked, and a check of it
//! where this machine is not `TARGET`.

use std::path::PathBuf;

use luminus_cli::{Linked, NotBuilt, Report, Sources, available_threads, executable};
use luminus_diagnostics::Severity;
use luminus_rules::Limits;
use luminus_structures::Map;
use luminus_target::Target;

use super::{Checked, TARGET, check_over};

/// The mark of a program that is built and run.
pub(crate) const RUN: &str = "RUN";

/// The mark of a line the program prints.
pub(crate) const PRINTS: &str = "PRINTS";

/// Whether a mark is `RUN`, with or without its status.
pub(crate) fn is_run(mark: &str) -> bool {
    let mark = mark.trim();
    mark == RUN
        || mark
            .strip_prefix(RUN)
            .is_some_and(|rest| rest.starts_with(' '))
}

/// Whether a mark is a line the program prints.
pub(crate) fn is_prints(mark: &str) -> bool {
    let mark = mark.trim_start();
    mark.trim_end() == PRINTS || mark.starts_with("PRINTS ")
}

/// What a program marked `RUN` must do: exit with `status` and print
/// `lines`, each ended by a newline.
struct Expected {
    status: i32,
    lines: Vec<String>,
}

/// What the marks of a text say the program does, none where it is not
/// marked `RUN`.
fn expected(text: &str) -> Result<Option<Expected>, String> {
    let mut run = None;
    let mut lines = Vec::new();
    for (index, line) in text.lines().enumerate() {
        for mark in line.split("//~").skip(1) {
            if is_prints(mark) {
                let printed = mark.trim_start().strip_prefix(PRINTS).unwrap_or_default();
                lines.push(printed.strip_prefix(' ').unwrap_or(printed).to_owned());
            } else if is_run(mark) {
                let status = match mark.trim().strip_prefix(RUN).map(str::trim) {
                    Some("") => 0,
                    Some(rest) => rest
                        .strip_prefix("status=")
                        .and_then(|status| status.parse::<i32>().ok())
                        .ok_or_else(|| {
                            format!(
                                "  line {}: a run is `//~ RUN` or `//~ RUN status=N`\n",
                                index + 1
                            )
                        })?,
                    None => 0,
                };
                run = Some(status);
            }
        }
    }
    if run.is_none() && !lines.is_empty() {
        return Err("  a program that marks what it prints is marked `//~ RUN`\n".to_owned());
    }
    Ok(run.map(|status| Expected { status, lines }))
}

/// Builds and runs a program marked `RUN`, and says how it differs from
/// its marks, or nothing.
pub(crate) fn runs_as_marked(checked: &Checked<'_>) -> Result<String, String> {
    let program = checked.program;
    let Some(built) = &program.built else {
        return Ok(String::new());
    };
    let Some(expected) = expected(&super::read_text(built)?)? else {
        return Ok(String::new());
    };
    let Some(host) = Target::host() else {
        return Ok(String::new());
    };
    if checked
        .report
        .diagnostics()
        .iter()
        .any(|diagnostic| diagnostic.code.severity() == Severity::Error)
    {
        return Ok("  a program marked `//~ RUN` reports an error, and is not run\n".to_owned());
    }
    let again;
    let report: &Report = if host == TARGET {
        &checked.report
    } else {
        let sources = Sources::load(
            &program.roots,
            &program.paths,
            &Map::default(),
            host,
            available_threads(),
        )
        .map_err(|error| format!("  {error}\n"))?;
        let mut sources = sources;
        sources.build(built);
        again = check_over(program, Limits::default(), &sources);
        &again
    };
    let folder = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("runs");
    std::fs::create_dir_all(&folder).map_err(|error| format!("  {error}\n"))?;
    let path = folder.join(program.name.replace(['/', '.'], "_"));
    if let Err(not) = executable(report, host, &path, &Linked::default()) {
        return Ok(match not {
            NotBuilt::NoBuild => "  marked `//~ RUN`, and the run holds no build\n".to_owned(),
            NotBuilt::Stopped(diagnostic) => {
                let mut how = "  marked `//~ RUN`, and the build stops:\n".to_owned();
                checked.write(&diagnostic, &mut how);
                how
            }
            NotBuilt::Clang(failed) => format!("  marked `//~ RUN`, and {failed}\n"),
        });
    }
    let finished = std::process::Command::new(&path)
        .output()
        .map_err(|error| format!("  the program did not start: {error}\n"))?;
    let mut how = String::new();
    let printed = String::from_utf8_lossy(&finished.stdout);
    let marked: String = expected
        .lines
        .iter()
        .map(|line| format!("{line}\n"))
        .collect();
    if printed != marked {
        how.push_str(&format!(
            "  the program printed:\n{printed}  and its marks say:\n{marked}"
        ));
    }
    match finished.status.code() {
        Some(status) if status == expected.status => {}
        Some(status) => how.push_str(&format!(
            "  the program exited with {status}, and its marks say {}\n",
            expected.status
        )),
        None => how.push_str("  the program was ended by a signal\n"),
    }
    Ok(how)
}
