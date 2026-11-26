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
//! Every other file waits in a queue on the files its paths reach, and
//! is checked once they are done (`parallel.rs`, `in_order`): no file
//! waits on one it does not reach, and the threads are started once a
//! run. A file is given the modules of the run as they are when it is
//! taken (`Program`, a value), which hold every module it reaches, and
//! what is below it (`Below`); it reads nothing else of the run, so its
//! module is a fact of its text, its name and the modules below it.
//! That is what lets a `Base`, modules checked once, stand under later
//! runs: a file that is a module of the base, with the same text and
//! each path reaching the same module, is taken from it.
//!
//! A file checked is grouped into its blocks, each elaborated in an
//! order in which it stands after the blocks it mentions; when its
//! blocks are done it is a `Module`, frozen, that the files above it
//! read with no lock. A block that is whole is frozen and shown to the
//! kernel where it was elaborated, before it is shared: the kernel's
//! walk keeps what the block states of its levels, which the blocks
//! after it read. The kernels of the threads of a run admit into one
//! set of blocks, over the blocks of the base.
//!
//! What is shown is final: a frozen block does not change, the blocks
//! it mentions are frozen, and a cycle of forward declarations is one
//! block, so nothing declared ahead is ever read as final. A block that
//! mentions one the kernel refused is refused in turn, and only the
//! first refusal is reported.
//!
//! A run reports what the files of its paths say. A file it reaches only
//! through a root says an error only where a file of the paths rests on
//! it (`reached_failures`): each file keeps the blocks of it that did not
//! stand, and the report walks from each block of the paths that failed,
//! through the blocks that failed with it, to the errors they rest on
//! (`language/errors.md`, What a run reports).
//!
//! A block is given the names and the rules of every block before it in
//! its file, so the blocks of a file are elaborated in their order. A
//! record taken in place of an elaboration enters at the call of
//! `elaborate`: what a block read of other modules is
//! `Elaborated::names_read` and `Elaborated::reads`.
//!
//! An elaboration and the kernel's check run on a thread nothing sized: a
//! walk that nests grows its own stack (`luminus_kernel`, `Limits`).
//!
//! Time: the order of the modules, the elaboration of the blocks over
//! the threads, the kernel's check of each, O(the text and the paths) of
//! a module taken from the base, O(the blocks that failed and what they
//! mention) for what a root says, and the sort of what is reported.
//! Space: the blocks of the run, and one region for each thread.

use luminus_diagnostics::{Code, Diagnostic, File, Location, Message, Severity, Value};
use luminus_elaborator::{
    Below, Failure, Gives, Header, Module, Names, Program, Stands, blocks, elaborate, written,
};
use luminus_kernel::{AdmittedBlocks, Kernel, Limits, Region, Rule};
use luminus_names::{Recorded, Unrecorded, Unsaid};
use luminus_structures::{ByteReader, Damaged};
use luminus_terms::crossing::Prototype;
use std::ops::Range;
use std::sync::Arc;

use crate::order::{Order, order};
use crate::parallel::in_order;
use crate::record::{Again, Record, Recording};
use crate::{Sources, available_threads};
use luminus_structures::{Map, Set};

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
    /// What the elaborator's core found and no diagnostic says yet, in
    /// the order of the diagnostics.
    unsaid: Vec<Unsaid<Location>>,
    not_checked: Vec<NotChecked>,
    /// The modules taken from the base of the run.
    taken: usize,
    /// The blocks the run elaborated, and those of them that stood.
    blocks: (usize, usize),
}

impl Report {
    /// The errors and the warnings, in the order they are reported.
    #[must_use]
    pub fn diagnostics(&self) -> &[Diagnostic<Location>] {
        &self.diagnostics
    }

    /// What the elaborator's core found wrong and no diagnostic of the
    /// language says yet (`luminus_names::Unsaid`): none where today's
    /// elaborator checked.
    #[must_use]
    pub fn unsaid(&self) -> &[Unsaid<Location>] {
        &self.unsaid
    }

    /// What could not be checked, in the order it is reported.
    #[must_use]
    pub fn not_checked(&self) -> &[NotChecked] {
        &self.not_checked
    }

    /// How many modules the run took from its base, checking none of
    /// them again.
    #[must_use]
    pub fn taken(&self) -> usize {
        self.taken
    }

    /// How many blocks the run elaborated, in every file it checked,
    /// and how many of them stood.
    #[must_use]
    pub fn blocks(&self) -> (usize, usize) {
        self.blocks
    }

    /// Whether the run fails: it has an error, or a warning that counts as
    /// one, or something no diagnostic says.
    #[must_use]
    pub fn fails(&self, deny_warnings: bool) -> bool {
        !self.unsaid.is_empty()
            || self
                .diagnostics
                .iter()
                .any(|diagnostic| deny_warnings || diagnostic.code.severity() == Severity::Error)
    }
}

/// What one file gives the report.
#[derive(Clone, Default)]
struct Found {
    diagnostics: Vec<Diagnostic<Location>>,
    unsaid: Vec<Unsaid<Location>>,
    not_checked: Vec<NotChecked>,
    /// Its externals that cross to C, in the order they are written.
    symbols: Vec<Symbol>,
    /// Its blocks that did not stand, in the order of the file.
    failed: Vec<Failed>,
    /// How many of its blocks this run elaborated, none where the file
    /// is taken from the base, and how many of them stood.
    blocks: (usize, usize),
}

/// A block of a file that did not stand, or a name it binds to what a
/// path ends in: what it said, and what it mentions that may not have
/// stood either, so that a definition that rests on it is led to its
/// cause (`reached_failures`).
#[derive(Clone)]
struct Failed {
    /// The address of the block, where a member kept a type.
    block: Option<usize>,
    statements: Vec<u32>,
    /// What it said, as a range of the diagnostics of its file.
    said: Range<usize>,
    /// What it found that no diagnostic says, as a range of those of its
    /// file.
    unsaid: Range<usize>,
    /// The blocks it mentions, by their addresses.
    mentions: Vec<usize>,
    /// Where each definition with no type that it mentions failed, and
    /// the declaration of each role it read.
    untyped: Vec<Failure>,
    /// The blocks of the heads of the rules its lemmas would state,
    /// which a block that mentions one may have read.
    heads: Vec<usize>,
    /// Its first name, and where it is written.
    name: String,
    at: Location,
}

/// An `external` that crosses to C, where it is written.
#[derive(Clone)]
struct Symbol {
    symbol: Vec<u8>,
    prototype: Prototype,
    place: Location,
}

/// Reads the files and goes no further: the syntax errors of every file.
/// O(the syntax errors, and the sort of them).
#[must_use]
pub fn check_syntax(sources: &Sources) -> Report {
    let mut diagnostics = Vec::new();
    for file in sources.files() {
        syntax_errors(sources, file, &mut diagnostics);
    }
    sorted(
        sources,
        &order(sources),
        (diagnostics, Vec::new()),
        Vec::new(),
    )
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
    (mut diagnostics, mut unsaid): (Vec<Diagnostic<Location>>, Vec<Unsaid<Location>>),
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
    unsaid.sort_by_key(|unsaid| {
        let at = unsaid.place;
        (place(at.file), at.start, at.end)
    });
    not_checked.sort_by_key(|left| place(left.file));
    Report {
        diagnostics,
        unsaid,
        not_checked,
        taken: 0,
        blocks: (0, 0),
    }
}

/// Checks the files.
#[must_use]
pub fn check(sources: &Sources) -> Report {
    check_within(sources, Limits::default())
}

/// Checks the files, each check within the bounds given.
#[must_use]
pub fn check_within(sources: &Sources, limits: Limits) -> Report {
    Base::none(limits).check(sources)
}

/// Checks the files, each block admitted by a kernel beside the one
/// given, within its bounds: whoever gives it reads what was admitted.
/// A file that is a module of the base is taken from it, where the
/// kernel stands on the base and checks within its bounds.
#[must_use]
pub fn check_with(sources: &Sources, kernel: &Kernel, base: &Base) -> Report {
    let run = run(sources, kernel, base, None, Records::Used, None);
    run.report(sources)
}

/// What elaborates each block of a run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Elaborator {
    /// Today's elaborator, each block it froze shown to the kernel.
    Today,
    /// The elaborator's core, each block it froze admitted by the checker
    /// (`luminus_elaboration::elaborate`). It runs nothing of today's
    /// elaborator or kernel: the names of each block are those the core
    /// gave the blocks before it.
    Core,
}

/// What a run does with the elaboration of each block besides what it
/// gives the run (`record.rs`).
#[derive(Clone, Copy)]
enum Records<'r> {
    /// Nothing more.
    Used,
    /// Keeps each, for the record of a base.
    Kept,
    /// Takes each from a record in place of elaborating it, and
    /// elaborates again beside its record each block that writes a name
    /// the function holds.
    Taken(&'r Record<'r>, &'r (dyn Fn(&str) -> bool + Sync)),
}

/// Modules checked once, which a later run takes where a file of it is
/// one of them: the same name, the same text, and each path it writes
/// reaching the same module. A module's check reads nothing else of its
/// run (`luminus_elaborator`, `Header`), so the key is inductive, each
/// module by the identity of those below it, as a build system keys an
/// action by its inputs. Each module is checked within the bounds of
/// the base, and its blocks are admitted beneath every run over it.
pub struct Base {
    limits: Limits,
    elaborator: Elaborator,
    admitted: AdmittedBlocks,
    /// Each module, by its name.
    modules: Map<String, Kept>,
}

/// A module of a base and what it was checked from.
struct Kept {
    text: String,
    /// Each path its file writes and the module it reaches, in the
    /// order of the file's edges.
    edges: Vec<(String, Arc<Module>)>,
    module: Arc<Module>,
    /// What its file reported, at its number in the run of the base.
    found: Found,
}

impl Base {
    /// No module, and checks within these bounds.
    #[must_use]
    pub fn none(limits: Limits) -> Self {
        Self::none_by(limits, Elaborator::Today)
    }

    /// No module, and checks within these bounds, each block elaborated
    /// by `elaborator`.
    #[must_use]
    pub fn none_by(limits: Limits, elaborator: Elaborator) -> Self {
        Self {
            limits,
            elaborator,
            admitted: AdmittedBlocks::default(),
            modules: Map::default(),
        }
    }

    /// Checks the files and keeps every module checked, with what the
    /// check of the files reports.
    #[must_use]
    pub fn new(sources: &Sources, limits: Limits) -> (Self, Report) {
        Self::new_by(sources, limits, Elaborator::Today)
    }

    /// Checks the files, each block elaborated by `elaborator`, and keeps
    /// every module checked, with what the check of the files reports.
    #[must_use]
    pub fn new_by(sources: &Sources, limits: Limits, elaborator: Elaborator) -> (Self, Report) {
        let none = Self::none_by(limits, elaborator);
        let kernel = none.kernel();
        let run = run(sources, &kernel, &none, None, Records::Used, None);
        Self::of_run(sources, (limits, elaborator), kernel, run)
    }

    /// Checks the files by the elaborator's core, as `new_by` does, and
    /// writes the record of every block it elaborated (`record.rs`).
    ///
    /// # Errors
    ///
    /// The record, where a block's elaboration holds a part no record
    /// holds; the base and its report stand all the same.
    pub fn new_recorded(
        sources: &Sources,
        limits: Limits,
    ) -> (Self, Report, Result<Vec<u8>, Unrecorded>) {
        let none = Self::none_by(limits, Elaborator::Core);
        let kernel = none.kernel();
        let mut run = run(sources, &kernel, &none, None, Records::Kept, None);
        let recordings = std::mem::take(&mut run.recordings);
        let files: Vec<(File, &Recording)> = run
            .order
            .files
            .iter()
            .filter(|file| run.modules[file.index()].is_some())
            .map(|file| (*file, &recordings[file.index()]))
            .collect();
        let record = crate::record::write(sources, &files);
        let (base, report) = Self::of_run(sources, (limits, Elaborator::Core), kernel, run);
        (base, report, record)
    }

    /// The base of the files taken from the record `new_recorded` wrote
    /// of the same files, by the same compiler, elaborating no block but
    /// those that write a name `again` holds, each beside its record and
    /// in the order drawn from `drawn`, or the engine's where none: what
    /// each of those says is given back. The base is the one the record
    /// was written of, and the report is that check's.
    ///
    /// # Errors
    ///
    /// Where the record is damaged, or is not of these files.
    pub fn from_record(
        sources: &Sources,
        limits: Limits,
        record: &[u8],
        again: &(dyn Fn(&str) -> bool + Sync),
        drawn: Option<u64>,
    ) -> Result<(Self, Report, Vec<Again>), Damaged> {
        let record = Record::read(record)?;
        let none = Self::none_by(limits, Elaborator::Core);
        let kernel = none.kernel();
        let mut run = run(
            sources,
            &kernel,
            &none,
            None,
            Records::Taken(&record, again),
            drawn,
        );
        let mut agains = Vec::new();
        for file in &run.order.files {
            let recording = std::mem::take(&mut run.recordings[file.index()]);
            if let Some(damaged) = recording.damaged {
                return Err(damaged);
            }
            agains.extend(recording.again);
        }
        let (base, report) = Self::of_run(sources, (limits, Elaborator::Core), kernel, run);
        Ok((base, report, agains))
    }

    /// The base a run with no base checked, with its report.
    fn of_run(
        sources: &Sources,
        (limits, elaborator): (Limits, Elaborator),
        kernel: Kernel,
        run: Run,
    ) -> (Self, Report) {
        let mut modules = Map::default();
        for file in sources.files() {
            let Some(module) = &run.modules[file.index()] else {
                continue;
            };
            let edges = sources
                .edges(file)
                .iter()
                .map(|edge| {
                    let to = edge.to.expect("a file checked reaches every path");
                    let reached = run.modules[to.index()].clone();
                    (
                        edge.path.clone(),
                        reached.expect("a file reached is checked first"),
                    )
                })
                .collect();
            let kept = Kept {
                text: sources.tree(file).text().to_owned(),
                edges,
                module: Arc::clone(module),
                found: run.found[file.index()].clone(),
            };
            modules.insert(sources.module(file).to_owned(), kept);
        }
        let base = Self {
            limits,
            elaborator,
            admitted: kernel.finish(),
            modules,
        };
        (base, run.report(sources))
    }

    /// A kernel that stands on the base: a run over it admits into a
    /// set of its own.
    #[must_use]
    pub fn kernel(&self) -> Kernel {
        Kernel::over(&self.admitted, self.limits)
    }

    /// What the check of each module of the base found wrong, at its
    /// places in the run of the base: each diagnostic, each finding no
    /// diagnostic says, and how many blocks did not stand with nothing
    /// said of their own, resting on another that did not.
    #[must_use]
    pub fn wrong(&self) -> (Vec<Diagnostic<Location>>, Vec<Unsaid<Location>>, usize) {
        let (mut diagnostics, mut unsaid, mut resting) = (Vec::new(), Vec::new(), 0);
        for kept in self.modules.values() {
            diagnostics.extend(kept.found.diagnostics.iter().cloned());
            unsaid.extend(kept.found.unsaid.iter().cloned());
            resting += kept
                .found
                .failed
                .iter()
                .filter(|failed| failed.said.is_empty() && failed.unsaid.is_empty())
                .count();
        }
        (diagnostics, unsaid, resting)
    }

    /// The blocks the base admitted.
    #[must_use]
    pub fn admitted(&self) -> &AdmittedBlocks {
        &self.admitted
    }

    /// Checks the files over the base.
    #[must_use]
    pub fn check(&self, sources: &Sources) -> Report {
        check_with(sources, &self.kernel(), self)
    }

    /// Checks the files over the base as `check` does, the elaborator's
    /// core running each block it elaborates in the order drawn from
    /// `seed`: every order says the same, so a report that differs from
    /// `check`'s is a defect of the core or its engine.
    #[must_use]
    pub fn check_drawn(&self, sources: &Sources, seed: u64) -> Report {
        run(
            sources,
            &self.kernel(),
            self,
            None,
            Records::Used,
            Some(seed),
        )
        .report(sources)
    }

    /// Checks the files over the base, and measures the elaborator's core
    /// on each block of each file checked: a module taken from the base
    /// is not checked, so not measured.
    #[must_use]
    pub fn measure(&self, sources: &Sources, measure: &Measure) -> Report {
        run(
            sources,
            &self.kernel(),
            self,
            Some(measure),
            Records::Used,
            None,
        )
        .report(sources)
    }

    /// The module a file is, where it is one of the base: what its file
    /// reported, at its number in this run. `reached` is the module each
    /// path of the file reaches. O(its text and its paths).
    fn taken(
        &self,
        sources: &Sources,
        file: File,
        reached: &[Arc<Module>],
    ) -> Option<(Found, Arc<Module>)> {
        let kept = self.modules.get(sources.module(file))?;
        let edges = sources.edges(file);
        let same = kept.text == sources.tree(file).text()
            && edges.len() == kept.edges.len()
            && edges.iter().zip(reached).zip(&kept.edges).all(
                |((edge, reached), (path, module))| {
                    *path == edge.path && Arc::ptr_eq(reached, module)
                },
            );
        if !same {
            return None;
        }
        let found = Found {
            diagnostics: kept
                .found
                .diagnostics
                .iter()
                .map(|diagnostic| {
                    diagnostic
                        .clone()
                        .map_places(|place| Location { file, ..place })
                })
                .collect(),
            unsaid: kept
                .found
                .unsaid
                .iter()
                .map(|unsaid| unsaid.clone().map_place(|place| Location { file, ..place }))
                .collect(),
            not_checked: kept
                .found
                .not_checked
                .iter()
                .map(|left| NotChecked {
                    file,
                    ..left.clone()
                })
                .collect(),
            symbols: kept
                .found
                .symbols
                .iter()
                .map(|symbol| Symbol {
                    place: Location {
                        file,
                        ..symbol.place
                    },
                    ..symbol.clone()
                })
                .collect(),
            failed: kept
                .found
                .failed
                .iter()
                .map(|failed| Failed {
                    at: Location { file, ..failed.at },
                    ..failed.clone()
                })
                .collect(),
            blocks: (0, 0),
        };
        Some((found, Arc::clone(&kept.module)))
    }
}

/// What the check of a run found: what each file reported and the
/// module each checked file is, by its number.
struct Run {
    diagnostics: Vec<Diagnostic<Location>>,
    not_checked: Vec<NotChecked>,
    order: Order,
    found: Vec<Found>,
    modules: Vec<Option<Arc<Module>>>,
    program: Program,
    taken: usize,
    /// What each file's check gives a record, by its number.
    recordings: Vec<Recording>,
}

impl Run {
    fn report(self, sources: &Sources) -> Report {
        let mut diagnostics = self.diagnostics;
        let mut not_checked = self.not_checked;
        // A file reached only through a root says only what a file of
        // the paths rests on.
        let mut unsaid = Vec::new();
        for file in self.order.files.iter().filter(|file| sources.named(**file)) {
            let found = &self.found[file.index()];
            diagnostics.extend(found.diagnostics.iter().cloned());
            unsaid.extend(found.unsaid.iter().cloned());
            not_checked.extend(found.not_checked.iter().cloned());
        }
        not_checked.retain(|left| sources.named(left.file));
        let (reached, reached_unsaid) = reached_failures(sources, &self.found);
        diagnostics.extend(reached);
        unsaid.extend(reached_unsaid);
        symbols_agree(sources, &self.order, &self.found, &mut diagnostics);
        let mut report = sorted(sources, &self.order, (diagnostics, unsaid), not_checked);
        report.taken = self.taken;
        report.blocks = self.found.iter().fold((0, 0), |(blocks, stood), found| {
            (blocks + found.blocks.0, stood + found.blocks.1)
        });
        report
    }
}

/// The errors of the files reached only through a root that a file of
/// the paths rests on (`language/errors.md`, What a run reports): from
/// each block of such a file that did not stand, to what it rests on
/// that did not stand either: the blocks it mentions, the definitions
/// with no type it mentions, the declarations of the roles it read, and
/// the lemmas whose rules are on a head it mentions; through each that
/// said no error, to those that did. Each of those says its errors once,
/// with a note at the definition of the paths that reached it first. A
/// block that stood rests on no failure, since the kernel admits a block
/// only over blocks it admitted, so the walk enters only blocks that
/// failed. O(the blocks that failed and their mentions).
fn reached_failures(
    sources: &Sources,
    found: &[Found],
) -> (Vec<Diagnostic<Location>>, Vec<Unsaid<Location>>) {
    let said_error = |file: File, failed: &Failed| {
        !failed.unsaid.is_empty()
            || found[file.index()].diagnostics[failed.said.clone()]
                .iter()
                .any(|diagnostic| diagnostic.code.severity() == Severity::Error)
    };
    let mut by_address = Map::default();
    let mut by_head: Map<usize, Vec<(File, usize)>> = Map::default();
    let mut by_module = Map::default();
    for file in sources.files() {
        by_module.insert(sources.module(file), file);
        for (index, failed) in found[file.index()].failed.iter().enumerate() {
            if let Some(address) = failed.block {
                by_address.insert(address, (file, index));
            }
            for head in &failed.heads {
                by_head.entry(*head).or_default().push((file, index));
            }
        }
    }
    let of_failure = |failure: &Failure| {
        let file = *by_module.get(&*failure.module)?;
        let index = found[file.index()]
            .failed
            .iter()
            .position(|failed| failed.statements.contains(&failure.statement))?;
        Some((file, index))
    };
    let next = |file: File, index: usize| -> Vec<(File, usize)> {
        let failed = &found[file.index()].failed[index];
        let mentioned = failed
            .mentions
            .iter()
            .filter_map(|address| by_address.get(address));
        // A block reads the rules on the heads it mentions; a name bound
        // to what a path ends in reads none.
        let ruled = failed
            .mentions
            .iter()
            .filter(|_| failed.block.is_some())
            .filter_map(|address| by_head.get(address));
        let untyped = failed.untyped.iter().filter_map(&of_failure);
        mentioned
            .copied()
            .chain(ruled.flatten().copied())
            .chain(untyped)
            .collect()
    };
    let mut reported = Vec::new();
    let mut unsaid = Vec::new();
    let mut seen: Set<(File, usize)> = Set::default();
    for file in sources.files().filter(|file| sources.named(*file)) {
        for (index, from) in found[file.index()].failed.iter().enumerate() {
            let mut work = next(file, index);
            while let Some((file, index)) = work.pop() {
                if sources.named(file) || !seen.insert((file, index)) {
                    continue;
                }
                let failed = &found[file.index()].failed[index];
                if !said_error(file, failed) {
                    work.extend(next(file, index));
                    continue;
                }
                let errors = found[file.index()].diagnostics[failed.said.clone()]
                    .iter()
                    .filter(|diagnostic| diagnostic.code.severity() == Severity::Error);
                for diagnostic in errors {
                    reported.push(
                        diagnostic.clone().with_note(
                            from.at,
                            Message::new("`{name}` rests on this definition, which did not stand")
                                .with("name", Value::Text(from.name.clone())),
                        ),
                    );
                }
                unsaid.extend(
                    found[file.index()].unsaid[failed.unsaid.clone()]
                        .iter()
                        .cloned(),
                );
            }
        }
    }
    (reported, unsaid)
}

/// What a run shares while its modules are checked.
struct Checking {
    program: Program,
    modules: Vec<Option<Arc<Module>>>,
    found: Vec<Found>,
    taken: usize,
    recordings: Vec<Recording>,
}

/// A file taken from the queue: what it is given to be checked by.
struct Taken {
    file: File,
    header: Header,
    program: Program,
    /// The module each path of the file reaches, in the order of its
    /// edges, where the base may hold the file.
    reached: Option<Vec<Arc<Module>>>,
}

/// The run of a check over `base`, each block the core elaborates in the
/// order drawn from `drawn`, or the engine's where none.
fn run(
    sources: &Sources,
    kernel: &Kernel,
    base: &Base,
    measure: Option<&Measure>,
    records: Records<'_>,
    drawn: Option<u64>,
) -> Run {
    let limits = kernel.limits();
    let base_elaborator = base.elaborator;
    let base = (kernel.beneath().same(&base.admitted) && limits == base.limits).then_some(base);
    let order = order(sources);
    let count = sources.files().len();
    let mut diagnostics = sources.diagnostics().to_vec();
    let mut not_checked = Vec::new();
    let checked = graph_errors(sources, &order, &mut diagnostics, &mut not_checked);

    let program = Program::of_paths(
        sources.roots().map(str::to_owned),
        sources.reached().iter().cloned(),
        sources.roles(),
    );
    // The files checked, in the order of the run, each with those it
    // waits on: the files its paths reach, each once.
    let files: Vec<File> = order
        .files
        .iter()
        .copied()
        .filter(|file| checked[file.index()])
        .collect();
    let mut thing = vec![usize::MAX; count];
    for (index, file) in files.iter().enumerate() {
        thing[file.index()] = index;
    }
    let waits_on: Vec<Vec<usize>> = files
        .iter()
        .map(|file| {
            let mut waits: Vec<usize> = sources
                .edges(*file)
                .iter()
                .filter_map(|edge| edge.to.map(|to| thing[to.index()]))
                .collect();
            waits.sort_unstable();
            waits.dedup();
            waits
        })
        .collect();
    // The longest chain of files that wait on each, found from the top:
    // a file stands after those it waits on.
    let mut rank = vec![0u32; files.len()];
    for index in (0..files.len()).rev() {
        for waited in &waits_on[index] {
            rank[*waited] = rank[*waited].max(rank[index] + 1);
        }
    }
    let checking = Checking {
        program,
        modules: vec![None; count],
        found: vec![Found::default(); count],
        taken: 0,
        recordings: (0..count).map(|_| Recording::default()).collect(),
    };
    // The file of each module, for a record that names a module.
    let files_by_name: Map<&str, u32> = match records {
        Records::Taken(..) => sources
            .files()
            .map(|file| (sources.module(file), file.index() as u32))
            .collect(),
        Records::Used | Records::Kept => Map::default(),
    };
    let take = |index: usize, checking: &Checking| {
        let file = files[index];
        let module = |file: &File| {
            checking.modules[file.index()]
                .clone()
                .expect("a file is checked after those it reaches")
        };
        let reached: Vec<Arc<Module>> = waits_on[index]
            .iter()
            .map(|waited| module(&files[*waited]))
            .collect();
        let name = sources.module(file);
        let header = Header {
            name: name.to_owned(),
            height: order.height[file.index()],
            library: sources.library(file),
            role_module: sources.role_module(file),
            bare: sources.bare(file).iter().map(module).collect(),
            below: Below::of(&reached),
            root_module: sources.root_module(file),
        };
        Taken {
            file,
            header,
            program: checking.program.clone(),
            reached: base.map(|_| {
                let edges = sources.edges(file).iter();
                edges
                    .map(|edge| module(&edge.to.expect("a file checked reaches every path")))
                    .collect()
            }),
        }
    };
    let work = |taken: Taken| {
        // A root module is checked for its `main`, which no base was.
        let from_base = base
            .filter(|_| !taken.header.root_module)
            .zip(taken.reached.as_deref())
            .and_then(|(base, reached)| base.taken(sources, taken.file, reached));
        match from_base {
            Some((found, module)) => (found, module, true, Recording::default()),
            None => {
                let (found, module, recording) = check_file(
                    sources,
                    (taken.file, taken.header, &taken.program),
                    (limits, base_elaborator, drawn),
                    kernel,
                    (measure, records, &files_by_name),
                );
                (found, module, false, recording)
            }
        }
    };
    let done = |index: usize,
                (found, module, taken, recording): (Found, Arc<Module>, bool, Recording),
                checking: &mut Checking| {
        let file = files[index];
        checking.recordings[file.index()] = recording;
        checking
            .program
            .add(file.index() as u32, Arc::clone(&module));
        checking.modules[file.index()] = Some(module);
        checking.found[file.index()] = found;
        checking.taken += usize::from(taken);
    };
    let checking = in_order(
        &waits_on,
        &rank,
        available_threads(),
        checking,
        take,
        work,
        done,
    );
    Run {
        diagnostics,
        not_checked,
        order,
        found: checking.found,
        modules: checking.modules,
        program: checking.program,
        taken: checking.taken,
        recordings: checking.recordings,
    }
}

/// `luminus dump core`: the report of a check, and each file a path of
/// the run names written as the core holds it (`language/errors.md`,
/// Terms), in the order of the run, each after a line with its module.
#[must_use]
pub fn dump_core(sources: &Sources, limits: Limits) -> (Report, String) {
    let base = Base::none(limits);
    let run = run(sources, &base.kernel(), &base, None, Records::Used, None);
    let mut out = String::new();
    for file in &run.order.files {
        let Some(module) = &run.modules[file.index()] else {
            continue;
        };
        if !sources.named(*file) {
            continue;
        }
        out.push_str(&format!("// {}\n", sources.module(*file)));
        out.push_str(&luminus_elaborator::dump_core(module, &run.program));
    }
    (run.report(sources), out)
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
/// A symbol has one C type (LUS6006, `language/compilation.md`, Declared
/// functions). A symbol is of the program, not of a module, so no
/// module's check keeps any of this: the run reads the externals each
/// module kept, one taken from a base too, in the order it reports them,
/// which no thread changes. The first declaration of a symbol fixes its
/// C type, and a later one that differs is LUS6006 with a note at the
/// first. A declared function of the library is an instruction of the
/// backend's table and no symbol of C, so the table holds none.
/// O(the externals of the run), with one map from a symbol to the first.
fn symbols_agree(
    sources: &Sources,
    order: &Order,
    found: &[Found],
    diagnostics: &mut Vec<Diagnostic<Location>>,
) {
    let mut first: Map<&[u8], &Symbol> = Map::default();
    for file in order.files.iter().filter(|file| !sources.library(**file)) {
        let mut symbols: Vec<&Symbol> = found[file.index()].symbols.iter().collect();
        symbols.sort_by_key(|symbol| symbol.place.start);
        for symbol in symbols {
            let Some(before) = first.get(&symbol.symbol[..]) else {
                first.insert(&symbol.symbol, symbol);
                continue;
            };
            if !before.prototype.agrees(&symbol.prototype) {
                diagnostics.push(
                    Diagnostic::new(
                        Code::SymbolWithTwoTypes,
                        symbol.place,
                        Message::new(
                            "its C type is not the one `{symbol}` has where it first has one",
                        )
                        .with(
                            "symbol",
                            Value::Text(String::from_utf8_lossy(&symbol.symbol).into_owned()),
                        ),
                    )
                    .with_note(
                        before.place,
                        Message::new("the symbol has its first C type here: its declaration, or a call of a copy"),
                    ),
                );
            }
        }
    }
}

/// What the measure of the elaborator's core against today's asks of a
/// check (`luminus_elaboration::measure`,
/// `scratchpad/kernel-on-machine/measure.py`).
pub struct Measure {
    /// The file the lines are appended to.
    pub lines: std::path::PathBuf,
    /// The seeds of the orders the core runs in beside the engine's.
    pub seeds: Vec<u64>,
    /// Where given, only a block with a statement of this name is
    /// measured.
    pub definition: Option<String>,
    /// What the process holds of the heap, read for what each block
    /// held at most (`measure_lines`).
    pub heap: &'static crate::Heap,
}

/// Where the variable `LUMINUS_MEASURE` names a file, a line beside the
/// engine's for each block checked (`luminus_elaboration`, `proposed.rs`):
/// `block`, then by tabs the name its first statement writes and whether
/// it stood.
fn stood_measured(name: &str, stood: bool) {
    use std::io::Write as _;
    let Some(path) = std::env::var_os("LUMINUS_MEASURE") else {
        return;
    };
    if let Ok(mut file) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
    {
        let _ = file.write_all(format!("block\tname={name}\tstood={stood}\n").as_bytes());
    }
}

/// Appends the lines of the measure of the elaborator's core to the file
/// `measure` names.
fn measured(measure: &Measure, lines: &str) {
    use std::io::Write as _;
    let written = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&measure.lines)
        .and_then(|mut out| out.write_all(lines.as_bytes()));
    if let Err(error) = written {
        eprintln!("the measure of the elaboration is not written: {error}");
    }
}

/// A line of the measure for each statement of a block in each order the
/// core ran in (`luminus_elaboration::measure`), its fields apart by tabs:
/// the file; where the statement begins, in bytes; its name; the order,
/// `engine` or the seed it was drawn from; the steps of the core's run;
/// what the elaborator of today says (that it stands, or the code and the
/// place of its fault); what the core says (that it stands, its block
/// admitted; why its block is not admitted, where no error is placed on
/// it; or its fault, or why its run stopped); whether the checker admits
/// the block the core froze; where both stand, whether the terms frozen by
/// the two are the same; and in an order drawn, whether its terms are
/// those of the engine's order; and the most bytes live at once while the
/// block was checked and measured, in every order, beyond those live
/// before it (`Heap::start`), the same on each line of the block.
fn measure_lines(
    file: &str,
    statement: &dyn Fn(u32) -> (String, u32),
    today: &dyn Fn(u32) -> Option<String>,
    measured: &[luminus_elaboration::Measured],
    held: usize,
) -> String {
    use luminus_elaboration::{CoreSaid, Unadmitted};
    let flat = |text: &str| text.replace(['\t', '\n'], " ");
    let compared = |parts: &Option<Option<String>>| match parts {
        None => "-".to_owned(),
        Some(None) => "same".to_owned(),
        Some(Some(at)) => format!("differ {}", flat(at)),
    };
    let mut lines = String::new();
    for line in measured {
        let (name, begins) = statement(line.statement);
        let order = line
            .seed
            .map_or_else(|| "engine".to_owned(), |seed| format!("seed {seed}"));
        let today = today(line.statement).unwrap_or_else(|| "stands".to_owned());
        let core = match &line.core {
            CoreSaid::Stands => "stands".to_owned(),
            CoreSaid::Unadmitted(why) => match why {
                Unadmitted::Beside => "unadmitted, refused beside it",
                Unadmitted::Unfrozen => "unadmitted, froze no block",
                Unadmitted::Checker => "unadmitted by the checker",
            }
            .to_owned(),
            CoreSaid::Refused { wrong, bytes } => match bytes {
                Some(bytes) => format!("{wrong} at {}..{}", bytes.start, bytes.end),
                None => wrong.clone(),
            },
            CoreSaid::Apart(form) => format!("apart {form}"),
            CoreSaid::Bounded => "bounded".to_owned(),
            CoreSaid::Panicked(said) => format!("panicked {}", flat(said)),
            CoreSaid::Stopped(why) => format!("stopped {}", flat(why)),
        };
        let admitted = match &line.admitted {
            None => "-".to_owned(),
            Some(Ok(())) => "yes".to_owned(),
            Some(Err(why)) => format!("no {}", flat(why)),
        };
        lines.push_str(&format!(
            "{file}\t{begins}\t{name}\torder: {order}\tsteps: {}\ttoday: {today}\tcore: {core}\tadmitted: {admitted}\tterms: {}\tengine's order: {}\theld: {held}\n",
            line.steps,
            compared(&line.parts),
            compared(&line.against_engine),
        ));
    }
    lines
}

fn check_file(
    sources: &Sources,
    (file, header, program): (File, Header, &Program),
    (limits, elaborator, drawn): (Limits, Elaborator, Option<u64>),
    kernel: &Kernel,
    (measure, records, files_by_name): (Option<&Measure>, Records<'_>, &Map<&str, u32>),
) -> (Found, Arc<Module>, Recording) {
    let tree = sources.tree(file);
    let at = |bytes: std::ops::Range<u32>| Location {
        file,
        start: bytes.start,
        end: bytes.end,
    };
    let mut found = Found::default();
    let statements: Vec<_> = tree.statements().collect();
    let root_module = header.root_module;
    let mut names = Names::new(header);
    let mut region = Region::new();
    let mut kernel = kernel.beside();
    let mut recording = Recording::default();
    let grouped = blocks(&statements);
    // Where the run takes the blocks from a record: the record, which
    // names to elaborate again, and the records of the file's blocks.
    let mut taking = None;
    if let Records::Taken(record, again) = records {
        let records = record
            .module(sources.module(file), tree.text())
            .map(ByteReader::new)
            .and_then(|mut records| match records.count()? == grouped.len() {
                true => Ok(records),
                false => Err(Damaged("a module of the record has other blocks")),
            });
        match records {
            Ok(records) => taking = Some((record, again, records)),
            Err(damaged) => {
                recording.damaged = Some(damaged);
                return (found, names.finish(), recording);
            }
        }
    }
    let module_named = |name: &str| match program.module(*files_by_name.get(name)?)? {
        Stands::Module(module) => Some(Arc::clone(module)),
        _ => None,
    };
    for block in grouped {
        let stretch = measure.map(|measure| measure.heap.start());
        let taken = taking.as_mut().map(|(record, _, records)| {
            let recorded = Recorded {
                blocks: &record.blocks,
                module: &module_named,
            };
            luminus_names::read_record(records, &recorded, (&names, program))
        });
        let elaborated = match (taken, elaborator) {
            (Some(Ok(elaborated)), _) => elaborated,
            (Some(Err(damaged)), _) => {
                recording.damaged = Some(damaged);
                return (found, names.finish(), recording);
            }
            (None, Elaborator::Today) => {
                let (elaborated, used) = elaborate(
                    &statements,
                    &block,
                    &names,
                    program,
                    region,
                    limits,
                    &mut kernel,
                );
                region = used;
                elaborated
            }
            (None, Elaborator::Core) => luminus_elaboration::elaborate(
                &statements,
                &block.statements,
                (&names, program),
                drawn,
            ),
        };
        let place = |place: luminus_elaborator::Place| {
            at(place.bytes(statements[place.statement as usize]))
        };
        let said = found.diagnostics.len();
        for diagnostic in &elaborated.diagnostics {
            found.diagnostics.push(diagnostic.clone().map_places(place));
        }
        let unsaid = found.unsaid.len();
        for left in &elaborated.unsaid {
            found.unsaid.push(left.clone().map_place(place));
        }
        // The first name a statement writes, and where.
        let named = |index: u32| {
            let statement = statements[index as usize];
            match written(statement).first() {
                Some(name) => (
                    statement.token_text(*name).to_owned(),
                    at(statement.token_bytes(*name)),
                ),
                None => {
                    let bytes = statement.node_bytes(statement.root());
                    (String::new(), at(bytes.start..bytes.start))
                }
            }
        };
        // A block taken from its record and named again is elaborated
        // again beside it, and what it says is given back.
        if let Some((_, again, _)) = &taking
            && block.statements.iter().any(|index| {
                let statement = statements[*index as usize];
                let names = written(statement);
                names.iter().any(|name| again(statement.token_text(*name)))
            })
        {
            let fresh = luminus_elaboration::elaborate(
                &statements,
                &block.statements,
                (&names, program),
                drawn,
            );
            let unsaid_of = |elaborated: &luminus_elaborator::Elaborated| {
                let unsaid = elaborated.unsaid.iter();
                unsaid
                    .map(|unsaid| (unsaid.place, unsaid.why.clone()))
                    .collect::<Vec<_>>()
            };
            let same = fresh.diagnostics == elaborated.diagnostics
                && unsaid_of(&fresh) == unsaid_of(&elaborated)
                && fresh.whole == elaborated.whole;
            recording.again.push(Again {
                module: sources.module(file).to_owned(),
                name: named(block.statements[0]).0,
                diagnostics: fresh
                    .diagnostics
                    .iter()
                    .map(|diagnostic| diagnostic.clone().map_places(place))
                    .collect(),
                unsaid: fresh
                    .unsaid
                    .iter()
                    .map(|unsaid| unsaid.clone().map_place(place))
                    .collect(),
                whole: fresh.whole,
                same,
            });
        }
        // The measure of the elaborator's core against today's
        // (`scratchpad/kernel-on-machine/design.md`, The measure).
        if let Some(measure) = measure.filter(|measure| {
            measure.definition.as_ref().is_none_or(|definition| {
                block
                    .statements
                    .iter()
                    .any(|index| named(*index).0 == *definition)
            })
        }) {
            let today = |index: u32| {
                elaborated
                    .diagnostics
                    .iter()
                    .find(|diagnostic| diagnostic.place.statement == index)
                    .map(|diagnostic| {
                        let at = place(diagnostic.place);
                        format!("{} at {}..{}", diagnostic.code, at.start, at.end)
                    })
            };
            let core = luminus_elaboration::measure(
                &statements,
                &block.statements,
                (&names, program),
                (elaborated.block.as_ref(), &elaborated.exports),
                &measure.seeds,
            );
            let held = stretch.map_or(0, crate::Stretch::end);
            let statement = |index: u32| {
                let statement = statements[index as usize];
                (named(index).0, statement.node_bytes(statement.root()).start)
            };
            let lines = measure_lines(sources.path(file), &statement, &today, &core, held);
            measured(measure, &lines);
        }
        found.blocks.0 += 1;
        stood_measured(&named(block.statements[0]).0, elaborated.whole);
        if elaborated.whole {
            found.blocks.1 += 1;
        } else {
            let (name, at) = named(block.statements[0]);
            found.failed.push(Failed {
                block: elaborated
                    .block
                    .as_ref()
                    .map(|block| Arc::as_ptr(block) as usize),
                statements: block.statements.clone(),
                said: said..found.diagnostics.len(),
                unsaid: unsaid..found.unsaid.len(),
                mentions: elaborated
                    .block
                    .iter()
                    .flat_map(|block| block.imports())
                    .map(|block| Arc::as_ptr(block) as usize)
                    .collect(),
                untyped: elaborated
                    .not_checked
                    .iter()
                    .filter_map(|left| left.failure.clone())
                    .chain(elaborated.roles_read.iter().filter_map(|role| {
                        let (module, statement) = program.role_declared_at(*role)?;
                        Some(Failure {
                            module: Arc::from(module),
                            statement,
                        })
                    }))
                    .collect(),
                heads: elaborated
                    .block
                    .iter()
                    .flat_map(|block| {
                        block
                            .members()
                            .filter_map(|member| Rule::head_stated(block, member))
                    })
                    .collect(),
                name,
                at,
            });
        }
        // A name bound to what a path ends in rests on it as a mention
        // does.
        for export in &elaborated.exports {
            let (mentions, untyped) = match &export.gives {
                Gives::Alias(Stands::Member(block, _)) => {
                    (vec![Arc::as_ptr(block) as usize], Vec::new())
                }
                Gives::Alias(Stands::Failed(failure)) => (Vec::new(), vec![failure.clone()]),
                _ => continue,
            };
            let (_, at) = named(export.statement);
            found.failed.push(Failed {
                block: None,
                statements: vec![export.statement],
                said: found.diagnostics.len()..found.diagnostics.len(),
                unsaid: found.unsaid.len()..found.unsaid.len(),
                mentions,
                untyped,
                heads: Vec::new(),
                name: export.name.clone(),
                at,
            });
        }
        // A declaration whose C type is known only at each copy has none
        // of its own: each copy that calls it gives one.
        for symbol in &elaborated.symbols {
            let Some(prototype) = &symbol.prototype else {
                continue;
            };
            found.symbols.push(Symbol {
                symbol: symbol.symbol.clone(),
                prototype: prototype.clone(),
                place: place(symbol.place),
            });
        }
        for left in &elaborated.not_checked {
            found.not_checked.push(NotChecked {
                file,
                name: format!("{}.{}", sources.module(file), left.name),
                because: left.mentions.clone(),
                imports: false,
            });
        }
        names.add(&elaborated);
        if matches!(records, Records::Kept) {
            recording.kept.push(elaborated);
        }
    }
    if taking.is_some_and(|(_, _, records)| !records.is_done()) {
        recording.damaged = Some(Damaged("bytes past the records of a module"));
    }
    // A root module built with no `main` is said at its start.
    if root_module && !names.defines(luminus_elaborator::MAIN) {
        found.diagnostics.push(Diagnostic::new(
            Code::WrongMain,
            at(0..0),
            Message::new("the root module of a build defines `main`, which the program runs"),
        ));
    }
    (found, names.finish(), recording)
}
