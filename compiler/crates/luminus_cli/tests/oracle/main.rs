//! The test of the oracle: the kernel refuses what it must, on its own.
//!
//! ```text
//! cargo test -p luminus_cli --test oracle -- [FILTER]... [operator=NAME]...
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
//! block and each mutant is shown again to a kernel with no shortcut, no
//! collection and the smallest stacks, which must answer the same.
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
//! Time: for each mutant, one copy of its block and two checks of it.

#[path = "../runner/mod.rs"]
mod runner;

mod copy;
mod mutants;
mod refusals;

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;
use std::hash::{DefaultHasher, Hash, Hasher};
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
use runner::{Program, caught, programs};

struct Options {
    filters: Vec<String>,
    operators: Vec<String>,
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

fn main() -> ExitCode {
    let mut options = Options {
        filters: Vec::new(),
        operators: Vec::new(),
    };
    for argument in std::env::args().skip(1) {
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
    in_parallel(&programs, available_threads(), |(name, path)| {
        // The copy nests as the terms do.
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(1 << 30)
                .spawn_scoped(scope, || {
                    if let Err(message) = caught(|| program(name, path, &options, &seen, &found)) {
                        found
                            .lock()
                            .unwrap()
                            .failures
                            .push(format!("{name}: the test panicked: {message}"));
                    }
                })
                .expect("a thread starts")
                .join()
                .expect("a panic is caught");
        });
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

/// Mutates the blocks of one program.
fn program(
    name: &str,
    path: &std::path::Path,
    options: &Options,
    seen: &Mutex<HashSet<u64>>,
    found: &Mutex<Found>,
) {
    let fail = |message: String| found.lock().unwrap().failures.push(message);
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
    let others = Others {
        poison_type: (Arc::clone(&poison), member(0)),
        poison: (Arc::clone(&poison), member(1)),
        once: (Arc::clone(&poison), member(2)),
        unit: unit_of(&blocks),
    };
    for block in &blocks {
        let print = fingerprint(block, &others);
        if !seen.lock().unwrap().insert(print) {
            continue;
        }
        found.lock().unwrap().blocks += 1;
        mutate(name, block, print, &kernel, &others, options, found);
    }
}

/// A hash of what a block holds, so that one block that several programs
/// elaborate is mutated once.
fn fingerprint(block: &Block, others: &Others) -> u64 {
    let mut hasher = DefaultHasher::new();
    let mut seen = |seen: copy::Seen<'_>| format!("{:?}", seen.form).hash(&mut hasher);
    walk(block, others, &mut seen);
    hasher.finish()
}

/// Shows a block's copy and each of its mutants to kernels beside the
/// one that admitted the block.
fn mutate(
    program: &str,
    block: &Arc<Block>,
    print: u64,
    kernel: &Kernel,
    others: &Others,
    options: &Options,
    found: &Mutex<Found>,
) {
    let fail = |message: String| {
        found
            .lock()
            .unwrap()
            .failures
            .push(format!("{program}, block {print:x}: {message}"));
    };
    for (change, said) in [
        (Change::Nothing, "its copy"),
        (Change::Names, "its copy with other names"),
    ] {
        for limits in [Limits::default(), plain()] {
            if let Err(why) = shown(kernel, block, &change, others, limits, None) {
                fail(format!("{said} is refused ({why:?})"));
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
            fail(format!("at a bound of no step it answers {verdict:?}"));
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
            fail(format!(
                "shown to a kernel that admitted none of its imports it answers {verdict:?}"
            ));
        }
    }
    let mut chosen: Vec<Mutant> = mutants(block, others);
    chosen.retain(|mutant| options.wants(mutant.operator));
    let lowered = options.wants(Operator::Ranks);
    for mutant in &chosen {
        let mut verdicts = Vec::new();
        for limits in [Limits::default(), plain()] {
            verdicts.push(shown(kernel, block, &mutant.change, others, limits, None));
        }
        record(found, mutant.operator, &verdicts);
        if verdicts.iter().any(Result::is_ok) {
            fail(format!(
                "a mutant is admitted: {:?}, {:?} ({}){}",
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
    // The ranks the block is admitted with, one lowered, where one is
    // above zero.
    if lowered {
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
                fail(format!(
                    "a rank lowered is admitted\n    the block states {:?}\n    with the ranks {:?}",
                    block.levels().edges(),
                    block.levels().ranks()
                ));
            }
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

fn record(found: &Mutex<Found>, operator: Operator, verdicts: &[Result<(), Wrong>]) {
    let mut found = found.lock().unwrap();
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
