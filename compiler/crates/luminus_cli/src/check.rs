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
//! each path reaching the same module, is taken from it, and a module of
//! a root that a run over a base checks is kept in the base for the runs
//! after it.
//!
//! A file checked is grouped into its blocks, each checked_block in an
//! order in which it stands after the blocks it mentions; when its
//! blocks are done it is a `Module`, frozen, that the files above it
//! read with no lock. A block that is whole is frozen and shown to the
//! admissions where it was checked, before it is shared: the admissions'
//! walk keeps what the block states of its levels, which the blocks
//! after it read. The threads of a run admit into one
//! set of blocks, over the blocks of the base.
//!
//! What is shown is final: a frozen block does not change, the blocks
//! it mentions are frozen, and a cycle of forward declarations is one
//! block, so nothing declared ahead is ever read as final. A block that
//! mentions one the admissions refused is refused in turn, and only the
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
//! its file, so the blocks of a file are checked_block in their order.
//!
//! A check of a block and the admissions's check run on a thread nothing sized: a
//! walk that nests grows its own stack (`luminus_rules`, `Limits`).
//!
//! Time: the order of the modules, the check of the blocks over
//! the threads, the admissions's check of each, O(the text and the paths) of
//! a module taken from the base and O(its blocks) to stand on what it
//! admitted where a run over the base checked it, O(the blocks that
//! failed and what they mention) for what a root says, and the sort of
//! what is reported. Space: the blocks of the run, one region for each
//! thread, and in a base each module a run over it reached.
//!
//! tidy(reads_origin): the command, which turns the place of each diagnostic into its bytes in the
//! file

use luminus_checker::check_block;
use luminus_copies::Copies;
use luminus_diagnostics::{Code, Diagnostic, File, Location, Message, Severity, Value};
use luminus_names::{
    Below, Failure, Gives, Header, Module, Names, Program, Stands, blocks, written,
};
use luminus_rules::terms::Block;
use luminus_rules::{Admissions, AdmittedBlocks, Limits, Prototype, Region, Rule};
use std::ops::Range;
use std::sync::{Arc, Mutex, OnceLock};

use crate::Sources;
use crate::order::{Order, order};
use crate::parallel::in_order;
use crate::walk_of_build;
pub(crate) use crate::walk_of_build::Build;
use luminus_structures::{Map, Set};

/// What could not be checked: a definition, behind the name of its
/// module, and the first name it mentions that has no type; or a module
/// and the module it imports that is not checked.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NotChecked {
    file: File,
    pub name: String,
    pub(crate) because: String,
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
    /// The modules taken from the base of the run.
    taken: usize,
    /// The modules of a root the run checked itself, each by its name,
    /// in the order their checks ended.
    of_roots: Vec<String>,
    /// Each module the run checked or took, in the order of the run, by
    /// its name, with what its check froze.
    modules: Vec<(String, Frozen)>,
    /// What the backend lowers a build from, where its root module's
    /// `main` stood.
    build: Option<Build>,
}

/// The blocks the check of a file froze, in the order of the file: each
/// block of statements, none where its check froze nothing.
pub type Frozen = Vec<Option<Arc<Block>>>;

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

    /// How many modules the run took from its base, checking none of
    /// them again.
    #[must_use]
    pub fn taken(&self) -> usize {
        self.taken
    }

    /// The modules of a root the run checked itself, each by its name,
    /// in the order their checks ended: those a base keeps once checked,
    /// which a later run over it takes.
    #[must_use]
    pub fn checked_of_roots(&self) -> &[String] {
        &self.of_roots
    }

    /// Each module the run checked or took, in the order of the run, by
    /// its name, with the blocks its check froze.
    #[must_use]
    pub fn modules(&self) -> &[(String, Frozen)] {
        &self.modules
    }

    /// What the backend lowers a build from, none in a check that is no
    /// build or where `main` did not stand.
    pub(crate) fn build(&self) -> Option<&Build> {
        self.build.as_ref()
    }

    /// The copies of a build, none in a check that is no build or where
    /// `main` did not stand.
    #[must_use]
    pub fn copies(&self) -> Option<&Copies> {
        self.build.as_ref().map(|build| &*build.copies)
    }

    /// Whether the run fails: it has an error, or a warning that counts as
    /// one.
    #[must_use]
    pub(crate) fn fails(&self, deny_warnings: bool) -> bool {
        self.diagnostics
            .iter()
            .any(|diagnostic| deny_warnings || diagnostic.code.severity() == Severity::Error)
    }
}

/// What one file gives the report.
#[derive(Clone, Default)]
struct Found {
    diagnostics: Vec<Diagnostic<Location>>,
    not_checked: Vec<NotChecked>,
    /// Its externals that cross to C, in the order they are written.
    symbols: Vec<Symbol>,
    /// Its blocks that did not stand, in the order of the file.
    failed: Vec<Failed>,
    /// What its check froze.
    frozen: Frozen,
    /// The erased copies of a build, where it is the root module.
    copies: Option<Arc<Copies>>,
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
    sorted(sources, &order(sources), diagnostics, Vec::new())
}

fn syntax_errors(sources: &Sources, file: File, diagnostics: &mut Vec<Diagnostic<Location>>) {
    for error in sources.reduced(file).syntax_errors() {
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
        taken: 0,
        of_roots: Vec::new(),
        modules: Vec::new(),
        build: None,
    }
}

/// Checks the files.
#[must_use]
pub fn check(sources: &Sources) -> Report {
    check_within(sources, Limits::default())
}

/// Checks the files, each check within the bounds given.
#[must_use]
fn check_within(sources: &Sources, limits: Limits) -> Report {
    Base::none(limits).check(sources)
}

/// Checks the files, each block admitted by a admissions beside the one
/// given, within its bounds: whoever gives it reads what was admitted.
/// A file that is a module of the base is taken from it, where the
/// admissions stands on the base and checks within its bounds.
#[must_use]
pub fn check_with(sources: &Sources, admissions: &Admissions, base: &Base) -> Report {
    let run = run(sources, admissions, base);
    run.report(sources)
}

/// Modules checked once, which a later run takes where a file of it is
/// one of them: the same name, the same text, and each path it writes
/// reaching the same module. A module's check reads nothing else of its
/// run (`luminus_checker`, `Header`), so the key is inductive, each
/// module by the identity of those below it, as a build system keys an
/// action by its inputs (Bazel's action cache, Shake's rules). Each
/// module is checked within the bounds of the base.
///
/// The modules of the base's own run are admitted beneath every run over
/// it. Beside them the base keeps each module of a root a run over it
/// checks, those it reaches through its roots and those of a root a path
/// of it names, with the blocks its check admitted (`Admissions::own`):
/// a later run whose file is the same takes it and stands on those blocks
/// (`Admissions::stand_on`), so a module of a library is checked once for
/// each set of limits however many runs reach it or name it, as a
/// library compiled once is imported (Lean's `.olean`). A file of no
/// root is the program of its run and is not kept. A run that asks for a
/// module another run is checking waits for it, and checks none twice.
/// Only what a run checks is kept: the base grows with what is asked of
/// it.
///
/// A base within other limits over one (`within`) stands on the same
/// modules of its own run, and takes from the other each module of the
/// roots given that it has checked: the runs over it check the rest
/// within its limits, and none of those modules again.
pub struct Base {
    limits: Limits,
    admitted: AdmittedBlocks,
    /// Each module of the base's own run, by its name.
    modules: Arc<Map<String, Kept>>,
    /// Each module of a root the runs over the base checked, by its name:
    /// one for each text and modules below it.
    of_roots: Mutex<Map<String, Vec<Arc<Kept>>>>,
    /// The base it takes the modules of some roots from, with those
    /// roots, where it is within other limits over it (`within`).
    over: Option<(Arc<Base>, Vec<String>)>,
}

/// A module of a base and what it was checked from, once it is checked.
struct Kept {
    text: String,
    /// Each path its file writes and the module it reaches, in the
    /// order of the file's edges.
    edges: Vec<(String, Arc<Module>)>,
    made: OnceLock<Made>,
}

/// What the check of a module of a base gave.
struct Made {
    module: Arc<Module>,
    /// What its file reported, at its number in the run that checked it.
    found: Found,
    /// The blocks its check admitted, which a run that takes it stands
    /// on; none for a module of the base's own run, whose blocks are
    /// beneath every run.
    own: AdmittedBlocks,
}

impl Kept {
    /// Whether a file of a run is this module: its text, and each path
    /// it writes reaching the same module. O(its text and its paths).
    fn is(&self, sources: &Sources, file: File, reached: &[Arc<Module>]) -> bool {
        let edges = sources.edges(file);
        self.text == sources.reduced(file).text()
            && edges.len() == self.edges.len()
            && edges.iter().zip(reached).zip(&self.edges).all(
                |((edge, reached), (path, module))| {
                    *path == edge.path && Arc::ptr_eq(reached, module)
                },
            )
    }
}

impl Made {
    /// What its file reported, at its number in a run. O(what it
    /// reported).
    fn found_at(&self, file: File) -> Found {
        let kept = &self.found;
        Found {
            diagnostics: kept
                .diagnostics
                .iter()
                .map(|diagnostic| {
                    diagnostic
                        .clone()
                        .map_places(|place| Location { file, ..place })
                })
                .collect(),
            not_checked: kept
                .not_checked
                .iter()
                .map(|left| NotChecked {
                    file,
                    ..left.clone()
                })
                .collect(),
            symbols: kept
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
                .failed
                .iter()
                .map(|failed| Failed {
                    at: Location { file, ..failed.at },
                    ..failed.clone()
                })
                .collect(),
            frozen: kept.frozen.clone(),
            copies: kept.copies.clone(),
        }
    }
}

/// What a file of a run gives: what it reported, its module, and whether
/// it was taken from a base, checking nothing.
type Given = (Found, Arc<Module>, bool);

impl Base {
    /// No module, and checks within these bounds.
    #[must_use]
    pub fn none(limits: Limits) -> Self {
        Self {
            limits,
            admitted: AdmittedBlocks::default(),
            modules: Arc::default(),
            of_roots: Mutex::default(),
            over: None,
        }
    }

    /// A base over another, whose runs check within these bounds: it
    /// stands on the modules of the other's own run, and takes from the
    /// other each module under one of the roots given that a run over
    /// the other checked, as that run checked it. A module of those
    /// roots the other has not checked is checked within these bounds,
    /// as any other. O(1).
    #[must_use]
    pub fn within(over: &Arc<Self>, limits: Limits, roots: &[&str]) -> Self {
        Self {
            limits,
            admitted: over.admitted.clone(),
            modules: Arc::clone(&over.modules),
            of_roots: Mutex::default(),
            over: Some((
                Arc::clone(over),
                roots.iter().map(|root| (*root).to_owned()).collect(),
            )),
        }
    }

    /// Checks the files and keeps every module checked, with what the
    /// check of the files reports.
    #[must_use]
    pub fn new(sources: &Sources, limits: Limits) -> (Self, Report) {
        let none = Self::none(limits);
        let admissions = none.admissions();
        let run = run(sources, &admissions, &none);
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
                text: sources.reduced(file).text().to_owned(),
                edges,
                made: OnceLock::from(Made {
                    module: Arc::clone(module),
                    found: run.found[file.index()].clone(),
                    own: AdmittedBlocks::default(),
                }),
            };
            modules.insert(sources.module(file).to_owned(), kept);
        }
        let base = Self {
            limits,
            admitted: admissions.finish(),
            modules: Arc::new(modules),
            of_roots: Mutex::default(),
            over: None,
        };
        (base, run.report(sources))
    }

    /// A admissions that stands on the base: a run over it admits into a
    /// set of its own.
    #[must_use]
    fn admissions(&self) -> Admissions {
        Admissions::over(&self.admitted, self.limits)
    }

    /// Checks the files over the base.
    #[must_use]
    pub fn check(&self, sources: &Sources) -> Report {
        check_with(sources, &self.admissions(), self)
    }

    /// The module a file of a run is: taken from the base where the base
    /// holds it, or checked by `check` and kept where no path of the run
    /// names the file. `reached` is the module each path of the file
    /// reaches. O(its text and its paths), and what `check` costs where
    /// it runs; a run that asks for a module another run is checking
    /// waits for that check.
    fn module(
        &self,
        sources: &Sources,
        file: File,
        reached: &[Arc<Module>],
        admissions: &Admissions,
        check: impl FnOnce() -> (Found, Arc<Module>, AdmittedBlocks),
    ) -> Given {
        let name = sources.module(file);
        if let Some(kept) = self.modules.get(name)
            && kept.is(sources, file, reached)
        {
            let made = kept.made.get().expect("a module of the base is checked");
            return (made.found_at(file), Arc::clone(&made.module), true);
        }
        if let Some(given) = self.taken_over(sources, file, reached, admissions) {
            return given;
        }
        let kept = {
            let mut kept = self
                .of_roots
                .lock()
                .expect("no check panics under the lock");
            let variants = kept.entry(name.to_owned()).or_default();
            match variants
                .iter()
                .find(|variant| variant.is(sources, file, reached))
            {
                Some(variant) => Some(Arc::clone(variant)),
                None if !sources.rooted(file) => None,
                None => {
                    let variant = Arc::new(Kept {
                        text: sources.reduced(file).text().to_owned(),
                        edges: sources
                            .edges(file)
                            .iter()
                            .map(|edge| edge.path.clone())
                            .zip(reached.iter().cloned())
                            .collect(),
                        made: OnceLock::new(),
                    });
                    variants.push(Arc::clone(&variant));
                    Some(variant)
                }
            }
        };
        let Some(kept) = kept else {
            let (found, module, _) = check();
            return (found, module, false);
        };
        let mut check = Some(check);
        let made = kept.made.get_or_init(|| {
            let check = check.take().expect("a module is checked once");
            let (found, module, own) = check();
            Made { module, found, own }
        });
        match check {
            // This run checked it, and its blocks are its own.
            None => (made.found_at(file), Arc::clone(&made.module), false),
            Some(_) if admissions.stand_on(&made.own) => {
                (made.found_at(file), Arc::clone(&made.module), true)
            }
            Some(check) => {
                let (found, module, _) = check();
                (found, module, false)
            }
        }
    }
}

impl Base {
    /// The module a file of a run is in the base this one is over, where
    /// the file is under one of the roots it takes and a run over that
    /// base checked the module: the same text and each path reaching the
    /// same module. O(its text and its paths, and the variants of its
    /// name).
    fn taken_over(
        &self,
        sources: &Sources,
        file: File,
        reached: &[Arc<Module>],
        admissions: &Admissions,
    ) -> Option<Given> {
        let (over, roots) = self.over.as_ref()?;
        let name = sources.module(file);
        let under = |root: &String| {
            name.strip_prefix(root.as_str())
                .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
        };
        if !roots.iter().any(under) {
            return None;
        }
        let variant = {
            let kept = over
                .of_roots
                .lock()
                .expect("no check panics under the lock");
            let variants = kept.get(name)?;
            Arc::clone(
                variants
                    .iter()
                    .find(|variant| variant.is(sources, file, reached))?,
            )
        };
        let made = variant.made.get()?;
        admissions
            .stand_on(&made.own)
            .then(|| (made.found_at(file), Arc::clone(&made.module), true))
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
    /// The files of a root the run checked itself, in the order their
    /// checks ended.
    of_roots: Vec<File>,
}

impl Run {
    fn report(mut self, sources: &Sources) -> Report {
        let mut diagnostics = self.diagnostics;
        let mut not_checked = self.not_checked;
        // A file reached only through a root says only what a file of
        // the paths rests on.
        for file in self.order.files.iter().filter(|file| sources.named(**file)) {
            let found = &self.found[file.index()];
            diagnostics.extend(found.diagnostics.iter().cloned());
            not_checked.extend(found.not_checked.iter().cloned());
        }
        not_checked.retain(|left| sources.named(left.file));
        diagnostics.extend(reached_failures(sources, &self.found));
        symbols_agree(sources, &self.order, &self.found, &mut diagnostics);
        let mut report = sorted(sources, &self.order, diagnostics, not_checked);
        report.taken = self.taken;
        report.of_roots = self
            .of_roots
            .iter()
            .map(|file| sources.module(*file).to_owned())
            .collect();
        report.modules = self
            .order
            .files
            .iter()
            .filter(|file| self.modules[file.index()].is_some())
            .map(|file| {
                let frozen = std::mem::take(&mut self.found[file.index()].frozen);
                (sources.module(*file).to_owned(), frozen)
            })
            .collect();
        report.build = self.order.files.iter().find_map(|&file| {
            let copies = self.found[file.index()].copies.take()?;
            let module = self.modules[file.index()].as_ref()?;
            Some(walk_of_build::built(copies, module, &self.program, file))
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
/// block that stood rests on no failure, since the admissions admits a block
/// only over blocks it admitted, so the walk enters only blocks that
/// failed. O(the blocks that failed and their mentions).
fn reached_failures(sources: &Sources, found: &[Found]) -> Vec<Diagnostic<Location>> {
    let said_error = |file: File, failed: &Failed| {
        found[file.index()].diagnostics[failed.said.clone()]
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
            }
        }
    }
    reported
}

/// What a run shares while its modules are checked.
struct Checking {
    program: Program,
    modules: Vec<Option<Arc<Module>>>,
    found: Vec<Found>,
    taken: usize,
    of_roots: Vec<File>,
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

fn run(sources: &Sources, admissions: &Admissions, base: &Base) -> Run {
    let limits = admissions.limits();
    let base = (admissions.beneath().same(&base.admitted) && limits == base.limits).then_some(base);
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
        of_roots: Vec::new(),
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
        let Taken {
            file,
            header,
            program,
            reached,
        } = taken;
        // A root module is checked for its `main`, which no base was.
        let base = base.filter(|_| !header.root_module);
        let check = move || check_file(sources, file, header, &program, admissions);
        match base.zip(reached.as_deref()) {
            Some((base, reached)) => base.module(sources, file, reached, admissions, check),
            None => {
                let (found, module, _) = check();
                (found, module, false)
            }
        }
    };
    let done = |index: usize,
                (found, module, taken): (Found, Arc<Module>, bool),
                checking: &mut Checking| {
        let file = files[index];
        checking
            .program
            .add(file.index() as u32, Arc::clone(&module));
        checking.modules[file.index()] = Some(module);
        checking.found[file.index()] = found;
        checking.taken += usize::from(taken);
        if !taken && sources.rooted(file) {
            checking.of_roots.push(file);
        }
    };
    let mut checking = in_order(
        &waits_on,
        &rank,
        sources.threads(),
        checking,
        take,
        work,
        done,
    );
    // A build walks its copies once every file is checked, from the
    // roots of its root module.
    if let Some(&file) = files.iter().find(|file| sources.root_module(**file))
        && let Some(module) = checking.modules[file.index()].clone()
    {
        let found = &mut checking.found[file.index()];
        let failed: Vec<usize> = found
            .failed
            .iter()
            .filter_map(|failed| failed.block)
            .collect();
        let statements: Vec<_> = sources.reduced(file).statements().collect();
        let built = walk_of_build::walked(
            &statements,
            (&module, &checking.program),
            admissions,
            &failed,
        );
        let place = |place: luminus_names::Place| {
            let written = place.written_in(&statements);
            let bytes = bytes_of(written.statement, written.at);
            Location {
                file,
                start: bytes.start,
                end: bytes.end,
            }
        };
        for diagnostic in built.diagnostics {
            found.diagnostics.push(diagnostic.map_places(place));
        }
        // A C function a copy calls has a C type at the copy.
        for symbol in built.symbols {
            let Some(prototype) = symbol.prototype else {
                continue;
            };
            found.symbols.push(Symbol {
                symbol: symbol.symbol,
                prototype,
                place: place(symbol.place),
            });
        }
        found.copies = built.copies;
    }
    Run {
        diagnostics,
        not_checked,
        order,
        found: checking.found,
        modules: checking.modules,
        program: checking.program,
        taken: checking.taken,
        of_roots: checking.of_roots,
    }
}

/// `luminus dump core`: the report of a check, and each file a path of
/// the run names written as the core holds it (`language/errors.md`,
/// Terms), in the order of the run, each after a line with its module.
#[must_use]
pub(crate) fn dump_core(sources: &Sources, limits: Limits) -> (Report, String) {
    let base = Base::none(limits);
    let run = run(sources, &base.admissions(), &base);
    let mut out = String::new();
    for file in &run.order.files {
        let Some(module) = &run.modules[file.index()] else {
            continue;
        };
        if !sources.named(*file) {
            continue;
        }
        out.push_str(&format!("// {}\n", sources.module(*file)));
        out.push_str(&luminus_checker::dump_core(module, &run.program));
    }
    (run.report(sources), out)
}

/// `luminus dump copies`: the report of a build, and its erased copies
/// written for people (`dump_copies.rs`), none where `main` did not
/// stand. A member is named as the root module's file writes it, and
/// elsewhere behind its module's path.
#[must_use]
pub(crate) fn dump_copies(sources: &Sources, limits: Limits) -> (Report, Option<String>) {
    let base = Base::none(limits);
    let run = run(sources, &base.admissions(), &base);
    // What names a member, beside the report, which takes the run whole;
    // a copy of the program costs nothing (`Program`).
    let program = run.program.clone();
    let roots: Vec<Arc<Module>> = run
        .order
        .files
        .iter()
        .filter(|file| sources.root_module(**file))
        .filter_map(|file| run.modules[file.index()].clone())
        .collect();
    let name = |owner: &luminus_copies::Owner| {
        let Some(block) = &owner.block else {
            return "_".to_owned();
        };
        for module in &roots {
            if let Some((_, name)) = module.names().written(block, owner.member) {
                return name.to_owned();
            }
        }
        match program.home(Arc::as_ptr(block) as usize) {
            Some(module) => match module.names().written(block, owner.member) {
                Some((_, name)) => format!("{}.{name}", module.name()),
                None => "_".to_owned(),
            },
            None => "_".to_owned(),
        }
    };
    let report = run.report(sources);
    let dumped = report
        .build()
        .map(|build| crate::dump_copies::written(&build.copies, &build.implementations, &name));
    (report, dumped)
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
        if !sources.reduced(file).syntax_errors().is_empty() {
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
        diagnostics.push(
            Diagnostic::new(
                Code::ModuleCycle,
                Location {
                    file: first,
                    start: written.start,
                    end: written.end,
                },
                Message::new("the modules reach one another: {cycle}")
                    .with("cycle", Value::List(names)),
            )
            .found_by("syntax.md#modules-and-visibility"),
        );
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

/// What checker the blocks of a file finds, and the module the file
/// is. Each block that is whole goes to the admissions as soon as it is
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

/// The bytes of a place in its file: what a report says where, read from
/// the origin of the statement (`luminus_abstract_syntax`, `origin.rs`).
pub(crate) fn bytes_of(
    statement: luminus_abstract_syntax::Statement<'_>,
    at: luminus_names::At,
) -> Range<u32> {
    let origin = statement.origin();
    match at {
        luminus_names::At::Text(text) => origin.text_bytes(text),
        luminus_names::At::Node(node) => origin.node_bytes(node),
        luminus_names::At::First(node) => origin.first_bytes(node),
        luminus_names::At::Before(node) => origin.before_bytes(node).unwrap_or_else(|| {
            let start = origin.node_bytes(node).start;
            start..start
        }),
    }
}

/// Checks one file into its module: what it reported, its module, and
/// the blocks its check admitted (`Admissions::own`), which a run that
/// takes the module from a base stands on.
fn check_file(
    sources: &Sources,
    file: File,
    header: Header,
    program: &Program,
    admissions: &Admissions,
) -> (Found, Arc<Module>, AdmittedBlocks) {
    let limits = admissions.limits();
    let reduced = sources.reduced(file);
    let at = |bytes: std::ops::Range<u32>| Location {
        file,
        start: bytes.start,
        end: bytes.end,
    };
    let mut found = Found::default();
    let statements: Vec<_> = reduced.statements().collect();
    let root_module = header.root_module;
    let mut names = Names::new(header);
    let mut region = Region::new();
    let mut admissions = admissions.beside();
    for block in blocks(&statements) {
        let (checked_block, used) = check_block(
            &statements,
            &block,
            &names,
            program,
            region,
            limits,
            &mut admissions,
        );
        region = used;
        found.frozen.push(checked_block.block().cloned());
        let place = |place: luminus_names::Place| {
            let written = place.written_in(&statements);
            at(bytes_of(written.statement, written.at))
        };
        let said = found.diagnostics.len();
        for diagnostic in &checked_block.diagnostics {
            found.diagnostics.push(diagnostic.clone().map_places(place));
        }
        // The first name a statement writes, and where.
        let named = |index: u32| {
            let statement = statements[index as usize];
            match written(statement).first() {
                Some(name) => (
                    statement.text(*name).to_owned(),
                    at(bytes_of(statement, luminus_names::At::Text(name.text()))),
                ),
                None => {
                    let bytes = bytes_of(statement, luminus_names::At::Node(statement.root()));
                    (String::new(), at(bytes.start..bytes.start))
                }
            }
        };
        if !checked_block.stands() {
            let (name, at) = named(block.statements[0]);
            found.failed.push(Failed {
                block: checked_block
                    .block()
                    .map(|block| Arc::as_ptr(block) as usize),
                statements: block.statements.clone(),
                said: said..found.diagnostics.len(),
                mentions: checked_block
                    .block()
                    .into_iter()
                    .flat_map(|block| block.imports())
                    .map(|block| Arc::as_ptr(block) as usize)
                    .collect(),
                untyped: checked_block
                    .not_checked
                    .iter()
                    .filter_map(|left| left.failure.clone())
                    .chain(checked_block.roles_read.iter().filter_map(|role| {
                        let (module, statement) = program.role_declared_at(*role)?;
                        Some(Failure {
                            module: Arc::from(module),
                            statement,
                        })
                    }))
                    .collect(),
                heads: checked_block
                    .block()
                    .into_iter()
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
        for export in &checked_block.exports {
            let (mentions, untyped) = match &export.gives {
                Gives::Alias(Stands::Member(block, _)) => {
                    (vec![Arc::as_ptr(block) as usize], Vec::new())
                }
                Gives::Alias(Stands::Failed(failure)) => (Vec::new(), vec![failure.clone()]),
                Gives::Own(_) | Gives::Alias(_) => continue,
            };
            let (_, at) = named(export.statement);
            found.failed.push(Failed {
                block: None,
                statements: vec![export.statement],
                said: found.diagnostics.len()..found.diagnostics.len(),
                mentions,
                untyped,
                heads: Vec::new(),
                name: export.name.clone(),
                at,
            });
        }
        // A declaration whose C type is known only at each copy has none
        // of its own: each copy that calls it gives one.
        for symbol in &checked_block.symbols {
            let Some(prototype) = &symbol.prototype else {
                continue;
            };
            found.symbols.push(Symbol {
                symbol: symbol.symbol.clone(),
                prototype: prototype.clone(),
                place: place(symbol.place),
            });
        }
        for left in &checked_block.not_checked {
            found.not_checked.push(NotChecked {
                file,
                name: format!("{}.{}", sources.module(file), left.name),
                because: left.mentions.clone(),
                imports: false,
            });
        }
        names.add(&checked_block);
    }
    // A root module built with no `main` is said at its start.
    if root_module && !names.defines(luminus_checker::MAIN) {
        found.diagnostics.push(Diagnostic::new(
            Code::WrongMain,
            at(0..0),
            Message::new("the root module of a build defines `main`, which the program runs"),
        ));
    }
    let own = admissions.own();
    (found, names.finish(), own)
}

/// The C of prototypes and `clang`'s declarations of them, which the
/// emitter's tests read too.
#[cfg(test)]
#[path = "../../luminus_backend/tests/c_prototypes/mod.rs"]
mod c_prototypes;

#[cfg(test)]
mod tests {
    use super::{Base, c_prototypes, run};
    use crate::Sources;
    use luminus_copies::{Implementation, Row};
    use luminus_names::names::Stands;
    use luminus_names::outside::implementation;
    use luminus_rules::Limits;
    use luminus_structures::Map;
    use luminus_target::Target;
    use std::path::PathBuf;

    /// How each declared function `hello.lus` reaches runs, as the run
    /// hands it to the backend beside the copies: `puts` and `exit` as
    /// the rows their roles play, and a declared function of the program
    /// as its C symbol.
    #[test]
    fn the_declared_functions_of_hello_run_as_rows_and_symbols() {
        let repository = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../..")
            .canonicalize()
            .expect("the repository");
        let declares = repository.join("compiler/target/declares_close.lus");
        std::fs::write(
            &declares,
            "public external close: function (handle: u32) -> u32;\n",
        )
        .expect("the file is written");
        let sources = Sources::load(
            &[("std".to_owned(), repository.join("library"))],
            &[repository.join("examples/hello.lus"), declares],
            &Map::default(),
            Target::Arm64Apple,
            1,
        )
        .expect("the files are read");
        let base = Base::none(Limits::default());
        let run = run(&sources, &base.admissions(), &base);
        assert!(run.diagnostics.is_empty(), "{:?}", run.diagnostics);
        let implementation_of = |module: &str, name: &str| {
            let module = run
                .modules
                .iter()
                .flatten()
                .find(|checked| checked.name().ends_with(module))
                .expect("the module is checked");
            let (_, Some(Stands::Member(block, member))) = module.field(name) else {
                panic!("`{name}` is no member of the module");
            };
            implementation(module.names(), &run.program, block, *member)
        };
        assert_eq!(
            implementation_of("std.effects", "puts"),
            Some(Implementation::Row(Row::Puts))
        );
        assert_eq!(
            implementation_of("std.effects", "exit"),
            Some(Implementation::Row(Row::Exit))
        );
        assert_eq!(
            implementation_of("declares_close.lus", "close"),
            Some(Implementation::Symbol(b"close".to_vec()))
        );
    }

    /// Every declared function of `tests/externals` that crosses to C is
    /// declared as `clang` declares its C prototype, on each target: the
    /// prototype the run keeps for it, which a call of it crosses at once
    /// the lowering writes the call.
    #[test]
    fn every_declared_function_of_the_externals_crosses_as_clang_declares_it() {
        let repository = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../..")
            .canonicalize()
            .expect("the repository");
        let externals = repository.join("tests/externals");
        let mut programs: Vec<(Vec<(String, PathBuf)>, PathBuf)> = Vec::new();
        for entry in std::fs::read_dir(&externals).expect("the folder is read") {
            let path = entry.expect("an entry").path();
            if path.extension().is_some_and(|extension| extension == "lus") {
                programs.push((Vec::new(), path));
            } else if path.join("main.lus").is_file() {
                programs.push((
                    vec![("app".to_owned(), path.join("app"))],
                    path.join("main.lus"),
                ));
            }
        }
        programs.sort();
        let mut prototypes = Vec::new();
        for (roots, file) in programs {
            let mut roots = roots;
            roots.push(("std".to_owned(), repository.join("library")));
            let sources = Sources::load(&roots, &[file], &Map::default(), Target::Arm64Apple, 1)
                .expect("the files are read");
            let base = Base::none(Limits::default());
            let run = run(&sources, &base.admissions(), &base);
            for found in &run.found {
                for symbol in &found.symbols {
                    let crosses = luminus_rules::refusals(&symbol.prototype).is_empty();
                    if crosses && !prototypes.contains(&symbol.prototype) {
                        prototypes.push(symbol.prototype.clone());
                    }
                }
            }
        }
        assert!(prototypes.len() >= 20, "{} prototypes", prototypes.len());
        let folder = repository.join("compiler/target/tmp");
        std::fs::create_dir_all(&folder).expect("the folder is made");
        let (compared, parted) = c_prototypes::parted(&prototypes, &folder, "externals");
        assert_eq!(compared, prototypes.len() * Target::ALL.len());
        assert!(
            parted.is_empty(),
            "{} of {compared} declarations part from clang's:\n{}",
            parted.len(),
            parted.join("\n")
        );
    }
}
