//! A build made into code: the copies of a checked build lowered to the
//! code form (`luminus_backend`, `lower.rs`), written as LLVM text, and
//! linked by `clang` into a program. The commands `dump code`, `build`
//! and `run` and the runner of the tests each make a program here.
//!
//! What stops the lowering is an error of the build at the start of the
//! file of `main`, since the copies keep no place of the source: a form
//! not lowered or written as LLVM text yet is LUS9004, which names the
//! form, the section of its rule and the row of `scratchpad/plan.md`
//! that lowers it; a fault of the copies or of the lowering is LUS9003.
//!
//! Time: the lowering's and the emitter's, O(the nodes of the copies and
//! the program written), and `clang`'s.

use std::path::Path;

use luminus_backend::code::Program;
use luminus_backend::llvm::{Facts, llvm_text};
use luminus_backend::lower::{NotLowered, lower};
use luminus_diagnostics::{Code, Diagnostic, Location, Message, Value};
use luminus_target::Target;

use crate::check::Build;
use crate::{ClangFailed, Linked, Output, Report, clang};

/// Why a build made no program.
#[derive(Debug)]
pub enum NotBuilt {
    /// The run has no build: the check failed, or `main` did not stand.
    NoBuild,
    /// The lowering or the emitter stopped, at the file of `main`.
    Stopped(Diagnostic<Location>),
    /// `clang` did not run, or refused the text.
    Clang(ClangFailed),
}

/// The error of a build at the start of the file of `main`.
fn stopped(build: &Build, code: Code, message: Message) -> NotBuilt {
    let place = Location {
        file: build.file,
        start: 0,
        end: 0,
    };
    NotBuilt::Stopped(Diagnostic::new(code, place, message))
}

/// The program of the code form a checked build lowers to.
///
/// # Errors
///
/// No build in the report, or what stops the lowering.
pub(crate) fn code(report: &Report) -> Result<Program, NotBuilt> {
    let build = report.build().ok_or(NotBuilt::NoBuild)?;
    let main = build.main.ok_or_else(|| {
        stopped(
            build,
            Code::CompilerFault,
            Message::new("the erased copies of the build hold no copy of `main`"),
        )
    })?;
    lower(
        &build.copies,
        main,
        &build.implementations,
        &build.data_symbols,
        &build.symbol_names,
    )
    .map_err(|not| {
        let said = Value::Text(not.to_string());
        let code = match not {
            NotLowered::Waits { .. } => Code::NotBuiltYet,
            NotLowered::Fault(_) | NotLowered::Refused(_) => Code::CompilerFault,
        };
        let declared = match not {
            NotLowered::Waits {
                declared: Some(declared),
                ..
            } => format!(", at the call of declared #{}", declared.index()),
            NotLowered::Waits { declared: None, .. }
            | NotLowered::Fault(_)
            | NotLowered::Refused(_) => String::new(),
        };
        let message = Message::new("{said}{declared}")
            .with("said", said)
            .with("declared", Value::Text(declared));
        stopped(build, code, message)
    })
}

/// The LLVM text of a checked build for a target, with the facts of
/// the proofs or with none.
///
/// # Errors
///
/// No build in the report, or what stops the lowering or the emitter.
pub(crate) fn text(report: &Report, (target, facts): (Target, Facts)) -> Result<String, NotBuilt> {
    let program = code(report)?;
    let build = report.build().ok_or(NotBuilt::NoBuild)?;
    llvm_text(&program, target, facts).map_err(|not| {
        let message = Message::new("{said}").with("said", Value::Text(not.to_string()));
        stopped(build, Code::NotBuiltYet, message)
    })
}

/// Makes the program of a checked build for a target at `path`, with
/// the facts of the proofs or with none, linked with the C library and
/// with what is `linked`.
///
/// # Errors
///
/// No build in the report, what stops the lowering or the emitter, or
/// `clang`'s failure.
pub fn executable(
    report: &Report,
    (target, facts): (Target, Facts),
    path: &Path,
    linked: &Linked,
) -> Result<(), NotBuilt> {
    let text = text(report, (target, facts))?;
    clang(&text, target, (Output::Program, path), linked).map_err(NotBuilt::Clang)
}
