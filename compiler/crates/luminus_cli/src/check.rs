//! The check of the files of a run, and what it reports.
//!
//! This is where the work of a run is ordered. The files are the modules
//! of the run, and the graph of what each reaches is read before
//! anything is checked (`sources.rs`). They are ordered by height and
//! then by path (`order.rs`): a module stands after those it reaches.
//! A file with a syntax error gives its syntax errors and is not checked
//! further. A file on a cycle, one that writes a path that reaches no
//! file, and one that reaches a file that is not checked, are listed as
//! not checked, each with the module it imports that it waits on.
//!
//! Every other file is grouped into its blocks, and each block is
//! elaborated in an order in which it stands after the blocks it
//! mentions. The files of one height reach none of each other, so they
//! are elaborated at the same time; when a height is done, each of its
//! files is a `Module`, frozen, that the files above it read with no
//! lock. A block that is whole is frozen and handed to the kernel at
//! once, and the kernel admits blocks on a thread of its own while
//! elaboration goes on.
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
//! elaboration, both enter at the call of `elaborate`: what a block read
//! of other modules is `Elaborated::names_read` and `Elaborated::reads`.
//!
//! The kernel and each elaboration nest on the stack of their thread as
//! deep as what they read, so each runs on a thread with a stack of
//! `STACK` bytes, and stops with LUS9002 at `DEPTH` levels, which that
//! stack holds.
//!
//! Time: the order of the modules, the elaboration of the blocks over
//! the threads a height at a time, the kernel's check of each, and the
//! sort of what is reported. Space: the blocks of the run, and one
//! region for each thread.

use std::sync::mpsc;

use luminus_diagnostics::{Code, Diagnostic, File, Location, Message, Severity, Value};
use luminus_elaborator::{Header, Module, Names, Program, blocks, elaborate};
use luminus_kernel::{Kernel, Limits, Refused, Region, Wrong};
use luminus_terms::Block;
use std::sync::Arc;

use crate::order::{Order, order};
use crate::{Sources, available_threads, parallel::in_parallel_with_stack};

/// The stack of a thread that elaborates or admits: a gigabyte, which
/// holds 32,768 levels of the rules (`Limits::LEVEL`). It is reserved and
/// not touched until a check nests that deep.
const STACK: usize = 1 << 30;

/// What could not be checked: a definition, behind the name of its
/// module, and the first name it mentions that has no type; or a module
/// and the module it imports that is not checked.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NotChecked {
    pub file: File,
    pub name: String,
    pub because: String,
    /// Whether it is a module, which imports; a definition mentions.
    pub imports: bool,
}

/// What a check found, in the order a run reports it: the modules in
/// the order of the run, a module after the ones it reaches and ties by
/// path, and inside a module by position (`language/errors.md`, What a
/// run reports).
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
        syntax_errors(sources, file, &mut diagnostics);
    }
    sorted(sources, &order(sources), diagnostics, Vec::new())
}

fn syntax_errors(sources: &Sources, file: File, diagnostics: &mut Vec<Diagnostic<Location>>) {
    for error in sources.tree(file).errors() {
        diagnostics.push(error.diagnostic().map_places(|bytes| Location {
            file,
            start: bytes.start,
            end: bytes.end,
        }));
    }
}

/// Puts what was found in the order of the run. A warning of a file
/// that no path of the run names is not said.
fn sorted(
    sources: &Sources,
    order: &Order,
    mut diagnostics: Vec<Diagnostic<Location>>,
    mut not_checked: Vec<NotChecked>,
) -> Report {
    // What is said of the roots comes first.
    let place = |file: File| {
        order
            .position
            .get(file.index())
            .map_or(0, |position| position + 1)
    };
    diagnostics.retain(|diagnostic| {
        diagnostic.code.severity() == Severity::Error || sources.named(diagnostic.place.file)
    });
    diagnostics.sort_by_key(|diagnostic| {
        let at = diagnostic.place;
        (place(at.file), at.start, at.end, diagnostic.code)
    });
    not_checked.sort_by_key(|left| place(left.file));
    Report {
        diagnostics,
        not_checked,
    }
}

/// Checks the files.
#[must_use]
pub fn check(sources: &Sources) -> Report {
    let limits = Limits::for_stack(STACK);
    let order = order(sources);
    let count = sources.files().len();
    let mut diagnostics = sources.diagnostics().to_vec();
    let mut not_checked = Vec::new();
    let checked = graph_errors(sources, &order, &mut diagnostics, &mut not_checked);

    let mut program = Program::new();
    for root in sources.roots() {
        program.root(root);
    }
    for (path, reached) in sources.reached() {
        program.reach(path.clone(), *reached);
    }
    let mut modules: Vec<Option<Arc<Module>>> = vec![None; count];
    let (to_kernel, proposed) = mpsc::channel::<Proposed>();
    let refused = std::thread::scope(|scope| {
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
        // The files of one height reach none of each other.
        let files: Vec<File> = order
            .files
            .iter()
            .copied()
            .filter(|file| checked[file.index()])
            .collect();
        for wave in
            files.chunk_by(|left, right| order.height[left.index()] == order.height[right.index()])
        {
            let work: Vec<(File, Header)> = wave
                .iter()
                .map(|file| {
                    let bare = sources.bare(*file).iter();
                    let header = Header {
                        name: sources.module(*file).to_owned(),
                        position: order.position[file.index()],
                        knows: sources.knows(*file),
                        bare: bare
                            .filter_map(|bare| modules[bare.index()].clone())
                            .collect(),
                    };
                    (*file, header)
                })
                .collect();
            let found =
                in_parallel_with_stack(&work, available_threads(), STACK, |(file, header)| {
                    check_file(sources, *file, header.clone(), &program, limits, &to_kernel)
                });
            for ((file, _), (found, module)) in work.iter().zip(found) {
                diagnostics.extend(found.diagnostics);
                not_checked.extend(found.not_checked);
                program.add(file.index() as u32, Arc::clone(&module));
                modules[file.index()] = Some(module);
            }
        }
        drop(to_kernel);
        match kernel.join() {
            Ok(refused) => refused,
            Err(panic) => std::panic::resume_unwind(panic),
        }
    });
    diagnostics.extend(refused);
    sorted(sources, &order, diagnostics, not_checked)
}

/// What the graph of the modules refuses, and which files are checked:
/// the syntax errors of every file, a cycle of modules (LUS1003), and
/// each file that is not checked for the module it imports, in the
/// order of the run, so that one pass tells every file. O(the files and
/// the paths between them).
fn graph_errors(
    sources: &Sources,
    order: &Order,
    diagnostics: &mut Vec<Diagnostic<Location>>,
    not_checked: &mut Vec<NotChecked>,
) -> Vec<bool> {
    let mut checked = vec![true; sources.files().len()];
    for file in sources.files() {
        if !sources.tree(file).errors().is_empty() {
            syntax_errors(sources, file, diagnostics);
            checked[file.index()] = false;
        }
    }
    let waits = |file: File, because: &str| NotChecked {
        file,
        name: sources.module(file).to_owned(),
        because: because.to_owned(),
        imports: true,
    };
    for cycle in &order.cycles {
        let first = cycle[0];
        let next = cycle[1 % cycle.len()];
        let names: Vec<Value> = cycle
            .iter()
            .chain([&first])
            .map(|file| Value::Text(sources.module(*file).to_owned()))
            .collect();
        // The cycle is said where its first module writes the path to
        // the next.
        let written = sources
            .edges(first)
            .iter()
            .find(|edge| edge.to == Some(next) && edge.place.is_some())
            .and_then(|edge| edge.place.clone())
            .unwrap_or(0..0);
        diagnostics.push(Diagnostic::new(
            Code::ModuleCycle,
            Location {
                file: first,
                start: written.start,
                end: written.end,
            },
            Message::new("the modules reach one another: {cycle}")
                .with("cycle", Value::List(names)),
        ));
    }
    for file in sources.files().filter(|file| order.on_cycle[file.index()]) {
        if checked[file.index()] {
            // A module on a cycle imports one on it.
            let imports = sources
                .edges(file)
                .iter()
                .find(|edge| edge.to.is_some_and(|to| order.on_cycle[to.index()]));
            let because = imports.map_or("itself", |edge| edge.path.as_str());
            not_checked.push(waits(file, because));
        }
        checked[file.index()] = false;
    }
    // A file stands after those it reaches, so one pass is enough.
    for file in &order.files {
        if !checked[file.index()] {
            continue;
        }
        let waits_on = sources
            .edges(*file)
            .iter()
            .find(|edge| edge.to.is_none_or(|to| !checked[to.index()]));
        if let Some(edge) = waits_on {
            not_checked.push(waits(*file, &edge.path));
            checked[file.index()] = false;
        }
    }
    checked
}

/// What elaborating the blocks of a file finds, and the module the file
/// is. Each block that is whole goes to the kernel as soon as it is
/// frozen.
fn check_file(
    sources: &Sources,
    file: File,
    header: Header,
    program: &Program,
    limits: Limits,
    to_kernel: &mpsc::Sender<Proposed>,
) -> (Found, Arc<Module>) {
    let tree = sources.tree(file);
    let at = |bytes: std::ops::Range<u32>| Location {
        file,
        start: bytes.start,
        end: bytes.end,
    };
    let mut found = Found::default();
    let statements: Vec<_> = tree.statements().collect();
    let mut names = Names::new(header);
    let mut region = Region::new();
    for block in blocks(&statements) {
        let (elaborated, used) = elaborate(&statements, &block, &names, program, region, limits);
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
                name: format!("{}.{}", sources.module(file), left.name),
                because: left.mentions.clone(),
                imports: false,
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
    (found, names.finish())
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
