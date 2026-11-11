//! The check of the files of a run, and what it reports.
//!
//! This is where the work of a run is ordered. A file with a syntax error
//! gives its syntax errors and is not checked further. Every other file is
//! grouped into its blocks, and each block is elaborated in an order in
//! which it stands after the blocks it mentions; the files are elaborated
//! at the same time, since no file reads another yet. A block that is
//! whole is frozen and handed to the kernel at once, and the kernel admits
//! blocks on a thread of its own while elaboration goes on.
//!
//! What is handed over is final: a frozen block does not change, the
//! blocks it mentions are frozen, and a cycle of forward declarations is
//! one block, so nothing declared ahead is ever read as final. An
//! elaborator reads the blocks before it as they were proposed, without
//! waiting for the kernel; a block that mentions one the kernel refused is
//! refused in turn, and only the first refusal is reported.
//!
//! The unit of work is one block and the names it needs. A queue of the
//! blocks whose mentions are ready, and a record taken in place of an
//! elaboration, both enter at the call of `elaborate`.
//!
//! The kernel and each elaboration nest on the stack of their thread as
//! deep as what they read, so each runs on a thread with a stack of
//! `STACK` bytes, and stops with LUS9002 at `DEPTH` levels, which that
//! stack holds.
//!
//! Time: the elaboration of the blocks over the threads, the kernel's
//! check of each, and the sort of what is reported. Space: the blocks of
//! the run, and one region for each thread.

use std::sync::mpsc;

use luminus_diagnostics::{Code, Diagnostic, File, Location, Message, Severity, Value};
use luminus_elaborator::{Names, blocks, elaborate};
use luminus_kernel::{Kernel, Limits, Refused, Region, Wrong};
use luminus_terms::Block;
use std::sync::Arc;

use crate::{Sources, available_threads, parallel::in_parallel_with_stack};

/// How deep the rules nest on a thread that elaborates or admits.
const DEPTH: u32 = 1 << 15;

/// The stack of such a thread: 32 kilobytes for each level. The largest
/// step between two levels, measured in a build that is not optimized, is
/// a `match` inside a branch of a `match`: near 20 kilobytes in the
/// elaborator and 12 in the kernel. A level of a value written with
/// constructors takes 8 and 3.5. The stack is reserved and not touched
/// until a check nests that deep.
const STACK: usize = (DEPTH as usize) * (32 << 10);

/// A definition that could not be checked, and the first name it mentions
/// that has no type.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NotChecked {
    pub file: File,
    pub name: String,
    pub mentions: String,
}

/// What a check found, in the order a run reports it: the files in the
/// order of their numbers, and inside a file by position
/// (`language/errors.md`, What a run reports).
pub struct Report {
    diagnostics: Vec<Diagnostic<Location>>,
    not_checked: Vec<NotChecked>,
}

impl Report {
    /// The errors and the warnings, in the order they are reported.
    #[must_use]
    pub fn diagnostics(&self) -> &[Diagnostic<Location>] {
        &self.diagnostics
    }

    /// What could not be checked, in the order it is reported.
    #[must_use]
    pub fn not_checked(&self) -> &[NotChecked] {
        &self.not_checked
    }

    /// Whether the run fails: it has an error, or a warning that counts as
    /// one.
    #[must_use]
    pub fn fails(&self, deny_warnings: bool) -> bool {
        self.diagnostics
            .iter()
            .any(|diagnostic| deny_warnings || diagnostic.code.severity() == Severity::Error)
    }
}

/// A block handed to the kernel, with where each of its members stands.
struct Proposed {
    block: Arc<Block>,
    places: Vec<Location>,
}

/// What one file gives the report.
#[derive(Default)]
struct Found {
    diagnostics: Vec<Diagnostic<Location>>,
    not_checked: Vec<NotChecked>,
}

/// Reads the files and goes no further: the syntax errors of every file.
/// O(the syntax errors, and the sort of them).
#[must_use]
pub fn check_syntax(sources: &Sources) -> Report {
    let mut diagnostics = Vec::new();
    for file in sources.files() {
        for error in sources.tree(file).errors() {
            diagnostics.push(error.diagnostic().map_places(|bytes| Location {
                file,
                start: bytes.start,
                end: bytes.end,
            }));
        }
    }
    sorted(diagnostics, Vec::new())
}

fn sorted(mut diagnostics: Vec<Diagnostic<Location>>, not_checked: Vec<NotChecked>) -> Report {
    diagnostics.sort_by_key(|diagnostic| {
        let place = diagnostic.place;
        (place.file, place.start, place.end, diagnostic.code)
    });
    Report {
        diagnostics,
        not_checked,
    }
}

/// Checks the files.
#[must_use]
pub fn check(sources: &Sources) -> Report {
    let limits = Limits {
        depth: DEPTH,
        ..Limits::default()
    };
    let files: Vec<File> = sources.files().collect();
    let (to_kernel, proposed) = mpsc::channel::<Proposed>();
    let (found, refused) = std::thread::scope(|scope| {
        let kernel = std::thread::Builder::new()
            .stack_size(STACK)
            .spawn_scoped(scope, move || {
                let mut kernel = Kernel::new(limits);
                let mut refused = Vec::new();
                for proposed in proposed {
                    if let Err(refusal) = kernel.admit(Arc::clone(&proposed.block)) {
                        refused.extend(refusal_diagnostic(&proposed, refusal));
                    }
                }
                refused
            })
            .expect("the system starts a thread");
        let found = in_parallel_with_stack(&files, available_threads(), STACK, |file| {
            check_file(sources, *file, limits, &to_kernel)
        });
        drop(to_kernel);
        let refused = match kernel.join() {
            Ok(refused) => refused,
            Err(panic) => std::panic::resume_unwind(panic),
        };
        (found, refused)
    });

    let mut diagnostics = refused;
    let mut not_checked = Vec::new();
    for file in found {
        diagnostics.extend(file.diagnostics);
        not_checked.extend(file.not_checked);
    }
    sorted(diagnostics, not_checked)
}

/// The syntax errors of a file, or what elaborating its blocks finds.
/// Each block that is whole goes to the kernel as soon as it is frozen.
fn check_file(
    sources: &Sources,
    file: File,
    limits: Limits,
    to_kernel: &mpsc::Sender<Proposed>,
) -> Found {
    let tree = sources.tree(file);
    let at = |bytes: std::ops::Range<u32>| Location {
        file,
        start: bytes.start,
        end: bytes.end,
    };
    let mut found = Found::default();
    if !tree.errors().is_empty() {
        for error in tree.errors() {
            found.diagnostics.push(error.diagnostic().map_places(at));
        }
        return found;
    }
    let statements: Vec<_> = tree.statements().collect();
    let mut names = Names::new();
    let mut region = Region::new();
    for block in blocks(&statements) {
        let (elaborated, used) = elaborate(&statements, &block, &names, region, limits);
        region = used;
        let place = |place: luminus_elaborator::Place| {
            at(place.bytes(statements[place.statement as usize]))
        };
        for diagnostic in &elaborated.diagnostics {
            found.diagnostics.push(diagnostic.clone().map_places(place));
        }
        for left in &elaborated.not_checked {
            found.not_checked.push(NotChecked {
                file,
                name: left.name.clone(),
                mentions: left.mentions.clone(),
            });
        }
        if let (true, Some(block)) = (elaborated.whole, &elaborated.block) {
            // The kernel's thread ends only with the run, so it takes it.
            let _ = to_kernel.send(Proposed {
                block: Arc::clone(block),
                places: elaborated.places.iter().copied().map(place).collect(),
            });
        }
        names.add(&elaborated);
    }
    found
}

/// What a refusal of the kernel is reported as: a defect of the compiler
/// at the member refused, a budget where the check reached its bound, and
/// nothing where the block mentions a block refused before it.
fn refusal_diagnostic(proposed: &Proposed, refused: Refused) -> Option<Diagnostic<Location>> {
    let place = *match refused.member {
        Some(member) => proposed.places.get(member.index()),
        None => proposed.places.first(),
    }?;
    match refused.reason {
        Wrong::NotAdmitted => None,
        Wrong::Bound => Some(Diagnostic::new(
            Code::BudgetPassed,
            place,
            Message::new("the kernel passed its bound of depth or of steps"),
        )),
        reason => Some(Diagnostic::new(
            Code::KernelRefuses,
            place,
            Message::new("the kernel says: {reason}")
                .with("reason", Value::Text(format!("{reason:?}"))),
        )),
    }
}
