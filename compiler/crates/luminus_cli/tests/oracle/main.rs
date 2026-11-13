//! The test of the oracle: the kernel refuses what it must, on its own.
//!
//! ```text
//! cargo test -p luminus_cli --test oracle -- [FILTER]... [operator=NAME]... [tunings=all]
//! ```
//!
//! Every program of `tests/` that the compiler accepts is checked by a
//! kernel the test owns, and each block that kernel admitted is written
//! again with one change that makes it wrong by construction
//! (`mutants.rs`), through a copy of the block (`copy.rs`). Each mutant is
//! shown to a kernel beside the first, which reads the same admitted
//! blocks, and must be refused. The elaborator has no part in it: what is
//! tested is the kernel's own check.
//!
//! Each block is also written again with no change, which must be
//! admitted, and with its names changed, which must be admitted too. Each
//! copy, and with `tunings=all` each mutant, is shown again to a kernel
//! with no shortcut, no collection and the smallest stacks, which must
//! answer the same.
//!
//! Every reason the kernel refuses for is in `reached` (`refusals.rs`),
//! matched with no rest: a reason the kernel gains does not compile here
//! until it is said which mutant reaches it or why none can. A whole run
//! fails where a reason said to be reached is not.
//!
//! A filter is a part of a path under `tests/`, and `operator=` a part of
//! the name of an operator. Each operator is tried at every place it
//! applies to. A block shared by several programs, as those of
//! `tests/std`, is mutated once. A program the compiler refuses in part
//! is mutated too: the blocks it admitted are admitted blocks.
//!
//! The programs are checked on every thread, each block they admit taken
//! once with its mutants; then the runs of mutants of every block are
//! spread over the threads, those of the largest blocks first.
//!
//! Time: for each mutant, one copy of its block and one check of it, two
//! with `tunings=all`. A mutant is refused where its change stands, so a
//! member of n places costs O(n^2) over its mutants. The kernel checks a
//! member by a walk whose state is in the frames of the thread, so a
//! check cannot be taken up at the place of a change.

#[path = "../runner/mod.rs"]
mod runner;

mod copy;
mod mutants;
mod refusals;

use std::cmp::Reverse;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::ops::Range;
use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

use luminus_cli::{Sources, available_threads, check_with, in_parallel};
use luminus_kernel::{
    Collection, Facts, Kernel, LeastRanks, Limits, Node, Ranks, Shortcuts, Stacks, Tuning, Wrong,
};
use luminus_terms::{Block, Class, Read, Target, TermBuilder};

use copy::{Change, Others, copy, walk};
use mutants::{Mutant, Operator, mutants, unit_of};
use refusals::{Reach, reached, reasons};
use runner::{Program, Tunings, caught, programs};

struct Options {
    filters: Vec<String>,
    operators: Vec<String>,
    /// Whether each mutant is also shown to a kernel with no shortcut.
    tunings: Tunings,
}

impl Options {
    /// Whether the run tries an operator.
    fn wants(&self, operator: Operator) -> bool {
        let name = format!("{operator:?}").to_lowercase();
        self.operators.is_empty() || self.operators.iter().any(|asked| name.contains(asked))
    }
}

/// What the run found.
#[derive(Default)]
struct Found {
    /// The reasons the mutants were refused for, each with how many.
    reasons: BTreeMap<String, usize>,
    /// The mutants tried and those refused, by operator.
    tried: BTreeMap<Operator, (usize, usize)>,
    failures: Vec<String>,
    blocks: usize,
}

impl Found {
    fn join(&mut self, other: Self) {
        for (reason, count) in other.reasons {
            *self.reasons.entry(reason).or_default() += count;
        }
        for (operator, (tried, refused)) in other.tried {
            let entry = self.tried.entry(operator).or_default();
            entry.0 += tried;
            entry.1 += refused;
        }
        self.failures.extend(other.failures);
        self.blocks += other.blocks;
    }
}

/// A block admitted, to be mutated, with the kernel that admitted it
/// and the mutants the run tries of it.
struct Unit {
    program: String,
    block: Arc<Block>,
    print: u64,
    kernel: Arc<Kernel>,
    others: Arc<Others>,
    mutants: Vec<Mutant>,
}

/// A piece of the work on a unit: the checks of its block that are no
/// mutant, or a run of its mutants.
enum Piece {
    Block(usize),
    Mutants(usize, Range<usize>),
}

impl Piece {
    fn unit(&self) -> usize {
        match self {
            Self::Block(unit) | Self::Mutants(unit, _) => *unit,
        }
    }
}

/// How many mutants a piece of work holds: enough that a piece costs
/// more than the thread it runs on, few enough that the largest block
/// is spread over every thread.
const RUN: usize = 32;

fn main() -> ExitCode {
    let mut arguments: Vec<String> = std::env::args().skip(1).collect();
    let mut options = Options {
        filters: Vec::new(),
        operators: Vec::new(),
        tunings: Tunings::take(&mut arguments),
    };
    for argument in arguments {
        if let Some(operator) = argument.strip_prefix("operator=") {
            options.operators.push(operator.to_lowercase());
        } else if argument.starts_with('-') {
            eprintln!("unknown option `{argument}`");
            return ExitCode::from(2);
        } else {
            options.filters.push(argument);
        }
    }
    let whole = options.filters.is_empty() && options.operators.is_empty();
    let programs: Vec<(String, std::path::PathBuf)> = programs(&options.filters)
        .into_iter()
        .filter(|(name, _)| !name.starts_with("syntax/"))
        .collect();
    std::panic::set_hook(Box::new(|_| {}));
    let seen: Mutex<HashSet<u64>> = Mutex::new(HashSet::new());
    let found: Mutex<Found> = Mutex::new(Found::default());

    // The programs are checked, each block they admit taken once with
    // its mutants. Then the pieces of work on every block are spread
    // over the threads: one block can be most of a run, since each of
    // its mutants is a check of all of it.
    let units = in_parallel(&programs, available_threads(), |(name, path)| {
        on_large_stack(|| {
            caught(|| program(name, path, &options, &seen, &found)).unwrap_or_else(|message| {
                let failure = format!("{name}: the test panicked: {message}");
                found.lock().unwrap().failures.push(failure);
                Vec::new()
            })
        })
    });
    let units: Vec<Unit> = units.into_iter().flatten().collect();
    let mut pieces = Vec::new();
    for (index, unit) in units.iter().enumerate() {
        pieces.push(Piece::Block(index));
        for start in (0..unit.mutants.len()).step_by(RUN) {
            pieces.push(Piece::Mutants(
                index,
                start..(start + RUN).min(unit.mutants.len()),
            ));
        }
    }
    // The pieces of the largest blocks first, which cost the most each:
    // taken last, one would end the run alone.
    pieces.sort_by_key(|piece| Reverse(units[piece.unit()].mutants.len()));
    in_parallel(&pieces, available_threads(), |piece| {
        let unit = &units[piece.unit()];
        let mut mine = Found::default();
        on_large_stack(|| {
            if let Err(message) = caught(|| match piece {
                Piece::Block(_) => block(unit, &options, &mut mine),
                Piece::Mutants(_, run) => mutate(unit, run.clone(), &options, &mut mine),
            }) {
                mine.failures.push(format!(
                    "{}, block {:x}: the test panicked: {message}",
                    unit.program, unit.print
                ));
            }
        });
        found.lock().unwrap().join(mine);
    });

    let found = found.into_inner().unwrap();
    let mut failures = found.failures;
    if whole {
        if let Err(missing) = refusals::whole() {
            failures.push(missing);
        }
        for reason in reasons() {
            let name = format!("{reason:?}");
            match reached(reason) {
                (_, Reach::Mutant) if !found.reasons.contains_key(&name) => {
                    failures.push(format!(
                        "no mutant is refused for {name}, which `reached` says one reaches"
                    ));
                }
                (_, Reach::Owed(how)) => eprintln!("OWED {name}: {how}"),
                _ => {}
            }
        }
    }
    for failure in &failures {
        eprintln!("FAILED {failure}");
    }
    let mut summary = String::new();
    for (operator, (tried, refused)) in &found.tried {
        let _ = writeln!(summary, "  {operator:?}: {refused} of {tried} refused");
    }
    for (reason, count) in &found.reasons {
        let _ = writeln!(summary, "  refused for {reason}: {count}");
    }
    eprint!("{summary}");
    eprintln!(
        "{} programs, {} blocks, {} failed",
        programs.len(),
        found.blocks,
        failures.len()
    );
    if failures.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// Runs a piece of work on a thread with the stack the copy needs: it
/// nests as the terms do.
fn on_large_stack<T: Send>(work: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(scope, work)
            .expect("a thread starts")
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
}

/// The bounds of a check with no shortcut, no collection and the
/// smallest stacks.
fn plain() -> Limits {
    Limits {
        tuning: Tuning {
            collection: Collection {
                during: usize::MAX,
                after: usize::MAX,
            },
            shortcuts: Shortcuts {
                computing: true,
                ..Shortcuts::NONE
            },
            stacks: Stacks::SMALLEST,
        },
        ..Limits::default()
    }
}

/// The block that declares `Poison`, a `free Type`, `poison`, its one
/// value, and `Once`, a `linear Type`, admitted: the members the edits
/// write. Each member is by its place: `Poison`, `poison`, `Once`.
fn poison(kernel: &mut Kernel) -> Arc<Block> {
    let mut builder = TermBuilder::new();
    let (type_, value, once) = (builder.reserve(), builder.reserve(), builder.reserve());
    let site = builder.site();
    let sort = builder.sort(Some(Class::Free), site);
    builder.external(type_, sort);
    let mention = builder.mention(Target::Own(type_), None);
    builder.external(value, mention);
    let site = builder.site();
    let sort = builder.sort(Some(Class::Linear), site);
    builder.external(once, sort);
    let shown = kernel.admit(
        builder.freeze().expect("poison freezes"),
        LeastRanks::new(Limits::default()),
    );
    shown.admitted.expect("poison is admitted");
    shown.block
}

/// Checks one program, and gives each block it admitted that no other
/// program gave before, with its mutants.
fn program(
    name: &str,
    path: &std::path::Path,
    options: &Options,
    seen: &Mutex<HashSet<u64>>,
    found: &Mutex<Found>,
) -> Vec<Unit> {
    let fail = |message: String| {
        found.lock().unwrap().failures.push(message);
        Vec::new()
    };
    let program = match Program::new(name, path) {
        Ok(program) => program,
        Err(error) => return fail(format!("{name}: {error}")),
    };
    let sources = match Sources::load(&program.roots, &program.paths, &HashMap::new(), 1) {
        Ok(sources) => sources,
        Err(error) => return fail(format!("{name}: {error}")),
    };
    let mut kernel = Kernel::new(Limits::default());
    let poison = poison(&mut kernel);
    // A program with errors is mutated too: the blocks it admitted are
    // admitted blocks.
    let _ = check_with(&sources, &kernel);
    let blocks: Vec<Arc<Block>> = kernel
        .admitted()
        .into_iter()
        .filter(|block| !Arc::ptr_eq(block, &poison))
        .collect();
    let member = |index| {
        poison
            .members()
            .nth(index)
            .expect("poison has three members")
    };
    let others = Arc::new(Others {
        poison_type: (Arc::clone(&poison), member(0)),
        poison: (Arc::clone(&poison), member(1)),
        once: (Arc::clone(&poison), member(2)),
        unit: unit_of(&blocks),
    });
    let kernel = Arc::new(kernel);
    let mut units = Vec::new();
    for block in blocks {
        let print = fingerprint(&block, &others);
        if !seen.lock().unwrap().insert(print) {
            continue;
        }
        let mut chosen = mutants(&block, &others);
        chosen.retain(|mutant| options.wants(mutant.operator));
        units.push(Unit {
            program: name.to_owned(),
            block,
            print,
            kernel: Arc::clone(&kernel),
            others: Arc::clone(&others),
            mutants: chosen,
        });
    }
    found.lock().unwrap().blocks += units.len();
    units
}

/// A hash of what a block holds, so that one block that several programs
/// elaborate is mutated once.
fn fingerprint(block: &Block, others: &Others) -> u64 {
    let mut hasher = DefaultHasher::new();
    let mut seen = |seen: copy::Seen<'_>| format!("{:?}", seen.form).hash(&mut hasher);
    walk(block, others, &mut seen);
    hasher.finish()
}

/// The checks of a block that are no mutant of it: its copies, which
/// must be admitted, at a bound of no step, shown to a kernel that
/// admitted none of its imports, and with a rank lowered.
fn block(unit: &Unit, options: &Options, found: &mut Found) {
    let Unit {
        program,
        block,
        print,
        kernel,
        others,
        ..
    } = unit;
    let fail = |found: &mut Found, message: String| {
        found
            .failures
            .push(format!("{program}, block {print:x}: {message}"));
    };
    for (change, said) in [
        (Change::Nothing, "its copy"),
        (Change::Names, "its copy with other names"),
    ] {
        for limits in [Limits::default(), plain()] {
            if let Err(why) = shown(kernel, block, &change, others, limits, None) {
                fail(found, format!("{said} is refused ({why:?})"));
            }
        }
    }
    // At a bound of no step, a block that types a body is refused for
    // the bound; shown to a kernel that admitted none of what it
    // imports, a block that imports is refused for that.
    let bodies = block.members().any(|member| {
        matches!(
            block.declaration(member),
            Some(luminus_terms::Declaration::Definition { .. })
        )
    });
    if bodies && options.wants(Operator::Bound) {
        let at_no_step = Limits {
            steps: 0,
            ..Limits::default()
        };
        let verdict = shown(kernel, block, &Change::Nothing, others, at_no_step, None);
        record(found, Operator::Bound, &[verdict]);
        if verdict != Err(Wrong::Bound) {
            fail(
                found,
                format!("at a bound of no step it answers {verdict:?}"),
            );
        }
    }
    if block.imports().next().is_some() && options.wants(Operator::NotAdmitted) {
        let alone = Kernel::new(Limits::default());
        let verdict = shown(
            &alone,
            block,
            &Change::Nothing,
            others,
            Limits::default(),
            None,
        );
        record(found, Operator::NotAdmitted, &[verdict]);
        if verdict != Err(Wrong::NotAdmitted) {
            fail(
                found,
                format!(
                    "shown to a kernel that admitted none of its imports it answers {verdict:?}"
                ),
            );
        }
    }
    // The ranks the block is admitted with, one lowered, where one is
    // above zero.
    if options.wants(Operator::Ranks) {
        let lowered = Arc::new(AtomicBool::new(false));
        let verdict = shown(
            kernel,
            block,
            &Change::Nothing,
            others,
            Limits::default(),
            Some(&lowered),
        );
        if lowered.load(Ordering::Relaxed) {
            record(found, Operator::Ranks, &[verdict]);
            if verdict.is_ok() {
                fail(
                    found,
                    format!(
                        "a rank lowered is admitted\n    the block states {:?}\n    with the ranks {:?}",
                        block.levels().edges(),
                        block.levels().ranks()
                    ),
                );
            }
        }
    }
}

/// Shows a run of the mutants of a block to kernels beside the one that
/// admitted it: each must be refused by the kernel, and, in a run of
/// every tuning, by a kernel with no shortcut too. That second check
/// costs about three times the first and finds only a rule wrong where
/// a shortcut stands in for it, so the run before a commit leaves it to
/// the run that closes a phase.
fn mutate(unit: &Unit, run: Range<usize>, options: &Options, found: &mut Found) {
    let Unit {
        program,
        block,
        print,
        kernel,
        others,
        mutants,
    } = unit;
    let limits: &[Limits] = match options.tunings {
        Tunings::All => &[Limits::default(), plain()],
        Tunings::Commit => &[Limits::default()],
    };
    for mutant in &mutants[run] {
        let verdicts: Vec<_> = limits
            .iter()
            .map(|limits| shown(kernel, block, &mutant.change, others, *limits, None))
            .collect();
        record(found, mutant.operator, &verdicts);
        if verdicts.iter().any(Result::is_ok) {
            found.failures.push(format!(
                "{program}, block {print:x}: a mutant is admitted: {:?}, {:?} ({}){}",
                mutant.operator,
                mutant.change,
                if verdicts[0].is_ok() {
                    "by the kernel"
                } else {
                    "with no shortcut"
                },
                place(block, &mutant.change, others),
            ));
        }
    }
}

/// Where a change is made, said for a failure: the member, its
/// declaration, and the form at the occurrence.
fn place(block: &Block, change: &Change, others: &Others) -> String {
    let Change::Term { at, .. } = change else {
        return String::new();
    };
    let mut said = String::new();
    let mut seen = |seen: copy::Seen<'_>| {
        if seen.at == *at {
            let declaration = seen.member.and_then(|member| block.declaration(member));
            said = format!(
                "\n    in {:?}, {:?}, in a type: {}, where code runs: {}\n    at {:?}",
                seen.member, declaration, seen.in_type, seen.runs, seen.form
            );
        }
    };
    walk(block, others, &mut seen);
    said
}

fn record(found: &mut Found, operator: Operator, verdicts: &[Result<(), Wrong>]) {
    let entry = found.tried.entry(operator).or_default();
    entry.0 += 1;
    if let Err(reason) = verdicts[0] {
        entry.1 += 1;
        *found.reasons.entry(format!("{reason:?}")).or_default() += 1;
    }
}

/// What a kernel beside the first answers of a copy of a block, with the
/// ranks it finds or with one of them lowered.
fn shown(
    kernel: &Kernel,
    block: &Arc<Block>,
    change: &Change,
    others: &Others,
    limits: Limits,
    lower: Option<&Arc<AtomicBool>>,
) -> Result<(), Wrong> {
    let builder = copy(block, change.clone(), others);
    let frozen = builder.freeze().map_err(|_| Wrong::Malformed)?;
    let mut beside = kernel.beside_within(limits);
    let ranks = LeastRanks::new(limits);
    let shown = match lower {
        Some(lowered) => beside.admit(
            frozen,
            Lowered {
                ranks,
                own: HashSet::new(),
                lowered: Arc::clone(lowered),
            },
        ),
        None => beside.admit(frozen, ranks),
    };
    shown.admitted.map(|_| ()).map_err(|refused| refused.reason)
}

/// The ranks a proposer finds, with the first above zero of a sort of
/// the block itself one lower. The ranks found are the least, so such a
/// rank is forced by a fact, which the one lowered breaks. A rank of a
/// path is not lowered: one at what the block it reads gives is not
/// stated, and lowering it changes nothing.
struct Lowered {
    ranks: LeastRanks,
    /// The levels asked of that are sorts of the block.
    own: HashSet<Node>,
    lowered: Arc<AtomicBool>,
}

impl Ranks for Lowered {
    fn holds(
        &mut self,
        facts: &mut Facts<'_>,
        lower: Option<Node>,
        steps: u32,
        upper: Option<Node>,
    ) -> Result<bool, Wrong> {
        for node in [lower, upper].into_iter().flatten() {
            if facts.below(node)?.is_none() {
                self.own.insert(node);
            }
        }
        self.ranks.holds(facts, lower, steps, upper)
    }

    fn mark(&self) -> usize {
        self.ranks.mark()
    }

    fn undo(&mut self, mark: usize) {
        self.ranks.undo(mark);
    }

    fn ranks(&self) -> Vec<(Node, u32)> {
        let mut ranks = self.ranks.ranks();
        if let Some(rank) = ranks
            .iter_mut()
            .find(|(node, rank)| *rank > 0 && self.own.contains(node))
        {
            rank.1 -= 1;
            self.lowered.store(true, Ordering::Relaxed);
        }
        ranks
    }
}
