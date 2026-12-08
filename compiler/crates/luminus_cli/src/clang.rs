//! The driver of `clang`, which reads the LLVM text of a build and
//! writes the program (`language/compilation.md`): `-O2
//! -ffp-contract=off`, so that nothing fuses an operation on floats the
//! program did not name, the libraries (`-l`) and their folders (`-L`),
//! and other inputs, objects or C files, linked beside. The text goes to
//! `clang` on its standard input, so no file holds it. Its Apple triple
//! names no version of the system, and `clang` gives it the one it links
//! for: that override is the one warning turned off
//! (`-Wno-override-module`).
//!
//! A build with no `clang` fails and says so: nothing else writes a
//! program. So does a build with a `clang` older than `OLDEST`, the
//! first that reads every construct the emitter writes. LLVM reads its
//! text strictly, so an older `clang` refuses what it does not know and
//! never misreads it: its version is read only where `clang` refused.
//!
//! Time: one run of `clang`. Space: what it says on its standard error.

use luminus_backend::target::triple;
use luminus_target::Target;
use std::fmt;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// The oldest LLVM that reads every construct the emitter writes
/// (`luminus_backend`, `llvm`): 19, which added the flag `nuw` of
/// `getelementptr` and of `trunc` and the attribute `range`. Apple
/// numbers its clang apart, and its first on LLVM 19 is 17.0.0 (Xcode
/// 16.3).
// tidy(constant): a mark: the version of LLVM the emitter's text needs
const OLDEST: u32 = 19;
// tidy(constant): a mark: the same version as Apple numbers its clang
const OLDEST_APPLE: u32 = 17;

/// What `clang` writes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Output {
    /// A program, linked.
    Program,
    /// One object, not linked: what a target other than the machine's
    /// builds here.
    Object,
}

/// What a build gives `clang` beside the text.
#[derive(Default)]
pub struct Linked {
    /// The libraries, each as `-l` names it.
    pub(crate) libraries: Vec<String>,
    /// The folders the libraries are looked for in.
    pub(crate) folders: Vec<PathBuf>,
    /// Objects and C files linked beside.
    pub(crate) inputs: Vec<PathBuf>,
}

/// Why `clang` wrote nothing.
#[derive(Debug)]
pub enum ClangFailed {
    /// No `clang` could be run.
    Missing(std::io::Error),
    /// `clang` ran and refused, with what it said.
    Refused(String),
    /// `clang` refused, and is older than `OLDEST`: the line it gives of
    /// its version.
    Old(String),
}

impl fmt::Display for ClangFailed {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Missing(error) => write!(
                out,
                "no `clang` could be run ({error}): a build needs `clang` on the path"
            ),
            Self::Refused(said) => write!(out, "`clang` refused the program:\n{said}"),
            Self::Old(found) => write!(
                out,
                "this build needs clang {OLDEST} or later, or Apple clang {OLDEST_APPLE} or later \
                 (LLVM {OLDEST}); found {found}"
            ),
        }
    }
}

/// Runs `clang` over the LLVM text of a program for a target, and
/// writes `output`.
///
/// # Errors
///
/// Where no `clang` runs, or where it refuses.
pub fn clang(
    text: &str,
    target: Target,
    output: (Output, &Path),
    linked: &Linked,
) -> Result<(), ClangFailed> {
    let mut command = Command::new("clang");
    command
        .arg(format!("--target={}", triple(target)))
        // The Apple triple of the text names no version of the system, and
        // `clang` overrides it with the one it links for, which is meant:
        // that warning alone is turned off.
        .args(["-O2", "-ffp-contract=off", "-Wno-override-module"])
        .args(["-x", "ir", "-", "-x", "none"])
        .args(&linked.inputs)
        .args(linked.folders.iter().map(|folder| {
            let mut argument = std::ffi::OsString::from("-L");
            argument.push(folder);
            argument
        }))
        .args(
            linked
                .libraries
                .iter()
                .map(|library| format!("-l{library}")),
        );
    if output.0 == Output::Object {
        command.arg("-c");
    }
    command
        .arg("-o")
        .arg(output.1)
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::piped());
    let mut running = command.spawn().map_err(ClangFailed::Missing)?;
    if let Some(mut input) = running.stdin.take() {
        input
            .write_all(text.as_bytes())
            .map_err(|error| ClangFailed::Refused(error.to_string()))?;
    }
    let finished = running
        .wait_with_output()
        .map_err(|error| ClangFailed::Refused(error.to_string()))?;
    if finished.status.success() {
        return Ok(());
    }
    if let Some(found) = version()
        && older(&found)
    {
        return Err(ClangFailed::Old(found));
    }
    Err(ClangFailed::Refused(
        String::from_utf8_lossy(&finished.stderr).into_owned(),
    ))
}

/// The first line `clang --version` writes, where it runs.
fn version() -> Option<String> {
    let said = Command::new("clang")
        .arg("--version")
        .stdin(Stdio::null())
        .stderr(Stdio::null())
        .output()
        .ok()?;
    let said = String::from_utf8_lossy(&said.stdout);
    said.lines().next().map(str::to_owned)
}

/// Whether a line of `clang --version` names a clang older than
/// `OLDEST`: `clang version 18.1.3`, as each distribution prefixes it, or
/// `Apple clang version 16.0.0`. A line read as no version is not.
fn older(line: &str) -> bool {
    let Some((_, after)) = line.split_once("clang version ") else {
        return false;
    };
    let major: String = after.chars().take_while(char::is_ascii_digit).collect();
    let Ok(major) = major.parse::<u32>() else {
        return false;
    };
    let oldest = if line.starts_with("Apple ") {
        OLDEST_APPLE
    } else {
        OLDEST
    };
    major < oldest
}

#[cfg(test)]
mod tests {
    use super::older;

    #[test]
    fn a_clang_before_llvm_19_is_older() {
        assert!(older("Ubuntu clang version 18.1.3 (1ubuntu1)"));
        assert!(older("Apple clang version 16.0.0 (clang-1600.0.26.6)"));
        assert!(!older("clang version 19.1.7"));
        assert!(!older("Homebrew clang version 21.1.0"));
        assert!(!older("Apple clang version 17.0.0 (clang-1700.0.13.3)"));
        assert!(!older("no version here"));
    }
}
