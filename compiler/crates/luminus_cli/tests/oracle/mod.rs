//! The test of the oracle: the kernel refuses what it must, on its own.
//!
//! ```text
//! cargo test -p luminus_cli --test programs -- net=oracle [FILTER]... [operator=NAME]... [tunings=all]
//! ```
//!
//! Every program of `tests/` that the compiler accepts is checked by a
//! kernel the run owns (the check every net shares, `programs.rs`), and each block that kernel admitted is written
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
//! The other way round, each block the elaborator refused for a rule
//! the kernel checks again, its terms written whole (`luminus_elaborator`,
//! `Elaborated::refused_for_a_rule`), is copied as it is and shown to a
//! kernel beside the first, which must refuse it too (`refusals_hold`):
//! where the kernel admits it, the elaborator refused a valid block, or
//! the kernel admits a wrong one.
//!
//! Every reason the kernel refuses for is in `reached` (`refusals.rs`),
//! matched with no rest: a reason the kernel gains does not compile here
//! until it is said which mutant reaches it or why none can. A whole run
//! fails where a reason said to be reached is not.
//!
//! A filter is a part of a path under `tests/`, and `operator=` a part of
//! the name of an operator. Each operator writes a mutant at every place
//! it applies to, and a run shows the kernel every one. A block shared by
//! several programs, as those of the library, is mutated once. A program
//! the compiler refuses in part is mutated too: the blocks it admitted
//! are admitted blocks.
//!
//! Each block a program admits is taken once with its mutants, and the
//! runs of its mutants are pieces of the work of the whole run. A run of
//! mutants is shown in one admission of a copy of its block, with the
//! term around each change tried in place (`try_in_place`,
//! `luminus_kernel`'s `tries.rs`); a mutant its try does not refuse, or
//! cannot answer for, is checked whole, and so is one of each kind as
//! evidence that a try answers what the check whole does (`select`).
//!
//! Time: for each run of mutants, a copy of its block with the term of
//! each try beside it and one walk of it, two with `tunings=all`, and for
//! each try the walk of its term until its refusal, a few steps past the
//! change; for each mutant checked whole, a copy and a check of its
//! block.

mod copy;
mod mutants;
mod refusals;

use std::collections::BTreeMap;
use std::fmt::Write;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::ops::Range;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use luminus_kernel::{
    Collection, Facts, Kernel, LeastRanks, Limits, Ranks, RowsByBlock, RowsInForce, Shortcuts,
    Stacks, Tried, Tuning, Wrong, rows_stated,
};
use luminus_terms::{Block, Class, Read, Site, Target, Term, TermBuilder};

use crate::runner::{Tunings, caught, on_large_stack};
use copy::{Change, Others, copy, copy_trying, walk};
use luminus_structures::{Map, Set};
use mutants::{Mutant, MutantKind, Operator, mutants, unit_of};
use refusals::{Reach, reached, reasons};

/// What a run asks of the oracle.
pub struct Options {
    operators: Vec<String>,
    /// Whether each mutant is also shown to a kernel with no shortcut.
    tunings: Tunings,
    /// The blocks mutated so far, by their fingerprint: a block that
    /// several programs elaborate is mutated once.
    seen: Mutex<Set<u64>>,
    /// The fingerprint of each block reached, by its address, with the
    /// block, so that no other block takes the address (`fingerprint`).
    prints: Mutex<Prints>,
    /// Whether the blocks of the base the programs are checked over were
    /// given to the oracle: with the first program, which reads them
    /// beneath its own.
    beneath: AtomicBool,
}

impl Options {
    /// The options of the oracle among the arguments, which it takes out:
    /// each `operator=`.
    pub fn take(arguments: &mut Vec<String>, tunings: Tunings) -> Self {
        let mut operators = Vec::new();
        arguments.retain(|argument| match argument.strip_prefix("operator=") {
            Some(operator) => {
                operators.push(operator.to_lowercase());
                false
            }
            None => true,
        });
        Self {
            operators,
            tunings,
            seen: Mutex::new(Set::default()),
            prints: Mutex::new(Map::default()),
            beneath: AtomicBool::new(false),
        }
    }

    /// Whether the run names an operator.
    pub fn asked(&self) -> bool {
        !self.operators.is_empty()
    }

    /// Whether the run tries an operator.
    fn wants(&self, operator: Operator) -> bool {
        let name = format!("{operator:?}").to_lowercase();
        self.operators.is_empty() || self.operators.iter().any(|asked| name.contains(asked))
    }
}

/// Chooses the evidence that a try is the check of its mutant: of the
/// mutants made at a place, one of each kind, on the smallest block that
/// has it, and every change to a whole member, which has no place to be
/// tried at. Each of those is checked whole too, and the two answers
/// must be the same; every other mutant is shown by its try alone.
///
/// A mutant is refused by the rule of the form it stands in, read at
/// the place it stands, so one of each kind tries each rule at each
/// place of a form, in a type and where code runs or not, for every
/// operator (`MutantKind`): it is where a try could part from the check
/// of its mutant, which a state left behind by the try, or read where
/// the try does not see it, would make wrong at some kind of place. The
/// block of the fewest mutants costs the least to check again; the
/// smallest of a kind over every program is the smallest in a run that
/// names its program, so a failure is repeated by that name.
///
/// Time: O(the mutants), and space O(the kinds). Gives how many mutants
/// are checked whole, and how many the units have.
pub fn select(units: &mut [Unit]) -> (usize, usize) {
    let all = units.iter().map(|unit| unit.mutants.len()).sum();
    let mut least: Map<&MutantKind, (usize, u64, usize, usize)> = Map::default();
    let mut evidence: Vec<Vec<bool>> = units
        .iter()
        .map(|unit| vec![false; unit.mutants.len()])
        .collect();
    for (unit, kept) in units.iter().enumerate() {
        for (index, mutant) in kept.mutants.iter().enumerate() {
            let Some(kind) = &mutant.kind else {
                evidence[unit][index] = true;
                continue;
            };
            let order = (kept.mutants.len(), kept.print, index, unit);
            least
                .entry(kind)
                .and_modify(|least| *least = (*least).min(order))
                .or_insert(order);
        }
    }
    for (_, _, index, unit) in least.into_values() {
        evidence[unit][index] = true;
    }
    let mut whole = 0;
    for (unit, evidence) in units.iter_mut().zip(evidence) {
        whole += evidence.iter().filter(|whole| **whole).count();
        unit.evidence = evidence;
    }
    (whole, all)
}

/// What the run found.
#[derive(Default)]
pub struct Found {
    /// The reasons the mutants were refused for, each with how many.
    reasons: BTreeMap<String, usize>,
    /// The mutants tried and those refused, by operator.
    tried: BTreeMap<Operator, (usize, usize)>,
    failures: Vec<String>,
    /// What the tries answered, with how many: none for a mutant with no
    /// place to be tried at.
    tries: BTreeMap<String, usize>,
    /// The blocks the elaborator refused for a rule that were shown to
    /// the kernel.
    refused_shown: usize,
}

impl Found {
    pub fn join(&mut self, other: Self) {
        for (reason, count) in other.reasons {
            *self.reasons.entry(reason).or_default() += count;
        }
        for (operator, (tried, refused)) in other.tried {
            let entry = self.tried.entry(operator).or_default();
            entry.0 += tried;
            entry.1 += refused;
        }
        self.failures.extend(other.failures);
        for (answer, count) in other.tries {
            *self.tries.entry(answer).or_default() += count;
        }
        self.refused_shown += other.refused_shown;
    }
}

/// A block admitted, to be mutated, with the kernel that admitted it
/// and the mutants the run tries of it.
pub struct Unit {
    program: String,
    block: Arc<Block>,
    print: u64,
    kernel: Arc<Kernel>,
    others: Arc<Others>,
    mutants: Vec<Mutant>,
    /// Whether each mutant is checked whole too (`select`).
    evidence: Vec<bool>,
    /// For each occurrence of the block, where a change there is tried:
    /// the nearest term above it that stands at one place of the block
    /// (`tried_at`).
    tried_at: Vec<Option<usize>>,
}

/// A piece of the work on a unit: the checks of its block that are no
/// mutant, or a run of its mutants.
pub enum Piece {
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

/// How many mutants a piece of work holds: enough that the copy and the
/// walk of its block are a small part of the piece, few enough that the
/// largest block is spread over every thread.
const RUN: usize = 256;

/// What a check of a block is estimated to cost for each mutant of it: a
/// check grows with the block, and this is what it came to on the
/// largest one. An estimate orders the work and changes no answer.
const EACH: Duration = Duration::from_nanos(600);

/// The pieces of the work on the units of a run, each with its estimate:
/// a run of mutants is a copy and a check of its block, and a try for
/// each mutant, a few steps of the walk.
pub fn pieces(units: &[Unit]) -> Vec<(Piece, Duration)> {
    let mut pieces = Vec::new();
    for (index, unit) in units.iter().enumerate() {
        let check = EACH * unit.mutants.len() as u32;
        // Its copies, each checked twice, a bound and a rank lowered.
        pieces.push((Piece::Block(index), check * 6));
        for start in (0..unit.mutants.len()).step_by(RUN) {
            let run = start..(start + RUN).min(unit.mutants.len());
            pieces.push((Piece::Mutants(index, run), check * 2));
        }
    }
    pieces
}

/// Does one piece of the work, and says what it found.
pub fn piece(units: &[Unit], piece: &Piece, options: &Options) -> Found {
    let unit = &units[piece.unit()];
    let mut found = Found::default();
    on_large_stack(|| {
        if let Err(message) = caught(|| match piece {
            Piece::Block(_) => block(unit, options, &mut found),
            Piece::Mutants(_, run) => mutate(unit, run.clone(), options, &mut found),
        }) {
            found.failures.push(format!(
                "{}, block {:x}: the test panicked: {message}",
                unit.program, unit.print
            ));
        }
    });
    found
}

/// Writes what the oracle found over a run, and says whether it passed.
/// Where the run is whole, every reason said to be reached must be.
pub fn finish(
    found: Found,
    programs: usize,
    blocks: usize,
    (checked_whole, all): (usize, usize),
    whole: bool,
) -> bool {
    let mut failures = found.failures;
    if whole {
        if let Err(missing) = refusals::whole() {
            failures.push(missing);
        }
        for reason in reasons() {
            let name = format!("{reason:?}");
            match reached(reason) {
                Reach::Mutant if !found.reasons.contains_key(&name) => {
                    failures.push(format!(
                        "no mutant is refused for {name}, which `reached` says one reaches"
                    ));
                }
                Reach::Owed(how) => eprintln!("OWED {name}: {how}"),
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
    for (answer, count) in &found.tries {
        let _ = writeln!(summary, "  tried in place: {answer}: {count}");
    }
    let _ = writeln!(
        summary,
        "  blocks the elaborator refused for a rule, shown to the kernel: {}",
        found.refused_shown
    );
    eprint!("{summary}");
    eprintln!(
        "oracle: {programs} programs, {blocks} blocks, {all} mutants, {checked_whole} of them checked whole too, {} failed",
        failures.len()
    );
    failures.is_empty()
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
            ..Tuning::default()
        },
        ..Limits::default()
    }
}

/// The block that declares `Poison`, a `free Type`, `poison`, its one
/// value, `Once`, a `linear Type`, `Grow`, a declared former of one
/// type, `OfItsThread`, a `tracked Type` with no instance, `Unshared`, a
/// `ghost Type` with no instance, `step`, a function of no binder that
/// runs and gives a `Poison`, and `arbitrary`, an erased function from a
/// type to a value of it with no body, admitted: the members the edits
/// write. Each member is by its place: `Poison`, `poison`, `Once`,
/// `Grow`, `OfItsThread`, `Unshared`, `step`, `arbitrary`.
pub fn poison(kernel: &mut Kernel) -> Arc<Block> {
    let mut builder = TermBuilder::new();
    let (type_, value, once) = (builder.reserve(), builder.reserve(), builder.reserve());
    let site = builder.site();
    let sort = builder.sort(Some(Class::Free), Some(site));
    builder.external(type_, sort);
    let mention = builder.mention(Target::Own(type_), None);
    // Held at `ghost`: a declared value in the program is an address.
    builder.external_held(
        value,
        mention,
        Some(Class::Ghost),
        None,
        luminus_terms::Polarities::MIXED,
        None,
    );
    let site = builder.site();
    let sort = builder.sort(Some(Class::Linear), Some(site));
    builder.external(once, sort);
    // `Grow: function (T: Type) -> free Type`.
    let grow = builder.reserve();
    let site = builder.site();
    let of = builder.sort(None, Some(site));
    let variable = builder.bind();
    let site = builder.site();
    let result = builder.sort(Some(Class::Free), Some(site));
    let binder = luminus_terms::Binder {
        type_: of,
        name: None,
        mark: None,
        constant: false,
        default: luminus_terms::Default::Written,
    };
    let grows = builder.function_type(luminus_terms::Kind::Erased, &[(variable, binder)], result);
    builder.external(grow, grows);
    // No instance of `NoMask` holds of it: of one thread.
    let of_its_thread = builder.reserve();
    let site = builder.site();
    let sort = builder.sort(Some(Class::Tracked), Some(site));
    builder.external(of_its_thread, sort);
    // No instance of `Capturable` holds of it: no lambda captures it.
    let unshared = builder.reserve();
    let site = builder.site();
    let sort = builder.sort(Some(Class::Ghost), Some(site));
    builder.external(unshared, sort);
    // `step: function () -> Poison`, which runs.
    let step = builder.reserve();
    let gives = builder.mention(Target::Own(type_), None);
    let steps = builder.function_type(luminus_terms::Kind::Runs, &[], gives);
    builder.external(step, steps);
    // `arbitrary: ghost function (T: Type) -> T`, a member with no body:
    // what it gives names no value the program holds.
    let arbitrary = builder.reserve();
    let site = builder.site();
    let of = builder.sort(None, Some(site));
    let variable = builder.bind();
    let gives = builder.variable(variable);
    let binder = luminus_terms::Binder {
        type_: of,
        name: None,
        mark: None,
        constant: false,
        default: luminus_terms::Default::Written,
    };
    let arbitrary_type =
        builder.function_type(luminus_terms::Kind::Erased, &[(variable, binder)], gives);
    builder.external(arbitrary, arbitrary_type);
    let shown = kernel.admit(
        builder.freeze().expect("poison freezes"),
        RowsInForce::default(),
        LeastRanks::new(Limits::default()),
    );
    shown.admitted.expect("poison is admitted");
    shown.block
}

/// The blocks a program's check admitted that no program gave before,
/// with their mutants. The kernel is the one the program was checked by,
/// with `poison` admitted first. A program with errors is mutated too:
/// the blocks it admitted are admitted blocks. The first program gives
/// the blocks of the base too, which every program reads beneath its
/// own and none admits.
pub fn units(name: &str, kernel: Kernel, poison: &Arc<Block>, options: &Options) -> Vec<Unit> {
    let mut blocks: Vec<Arc<Block>> = kernel
        .admitted()
        .into_iter()
        .filter(|block| !Arc::ptr_eq(block, poison))
        .collect();
    if !options.beneath.swap(true, Ordering::Relaxed) {
        blocks.extend(kernel.beneath().blocks());
    }
    let others = Arc::new(others(&kernel, poison));
    let kernel = Arc::new(kernel);
    let mut units = Vec::new();
    for block in blocks {
        let print = fingerprint(&block, &others, &options.prints);
        if !options.seen.lock().unwrap().insert(print) {
            continue;
        }
        let mut chosen = mutants(&block, &others);
        chosen.retain(|mutant| options.wants(mutant.operator));
        let tried_at = tried_at(&block, &others);
        units.push(Unit {
            program: name.to_owned(),
            block,
            print,
            kernel: Arc::clone(&kernel),
            others: Arc::clone(&others),
            evidence: Vec::new(),
            mutants: chosen,
            tried_at,
        });
    }
    units
}

/// What the mutants of a kernel's blocks name of other blocks: the
/// members of `poison`, and a `Unit` among the blocks admitted.
fn others(kernel: &Kernel, poison: &Arc<Block>) -> Others {
    let member = |index| {
        poison
            .members()
            .nth(index)
            .expect("poison has eight members")
    };
    let unit = unit_of(&kernel.admitted()).or_else(|| unit_of(&kernel.beneath().blocks()));
    Others {
        poison_type: (Arc::clone(poison), member(0)),
        poison: (Arc::clone(poison), member(1)),
        once: (Arc::clone(poison), member(2)),
        grow: (Arc::clone(poison), member(3)),
        of_its_thread: (Arc::clone(poison), member(4)),
        unshared: (Arc::clone(poison), member(5)),
        step: (Arc::clone(poison), member(6)),
        arbitrary: (Arc::clone(poison), member(7)),
        unit: unit.clone(),
        unit_value: unit.and_then(|(block, former)| {
            let value = *block.constructors(former).first()?;
            Some((block, value))
        }),
    }
}

/// Shows the kernel each block a program's check refused for a rule the
/// kernel checks again, copied as it is, each with where it stands: each
/// must be refused. One admission of a copy of each.
pub fn refusals_hold(
    name: &str,
    kernel: &Kernel,
    poison: &Arc<Block>,
    refused: &[(Arc<Block>, String)],
) -> Found {
    let others = others(kernel, poison);
    let mut found = Found::default();
    for (block, place) in refused {
        let limits = kernel.limits();
        let shown = shown(
            kernel,
            block,
            &Change::Nothing,
            &others,
            limits,
            Proposer::Least,
        );
        found.refused_shown += 1;
        if shown.is_ok() {
            found.failures.push(format!(
                "{name}: the kernel admits the block at {place}, which the elaborator refused \
                 for a rule"
            ));
        }
    }
    found
}

/// The fingerprint of each block reached, by its address, with the block.
type Prints = Map<usize, (Arc<Block>, u64)>;

/// A hash of what a block holds, what it states of each member, and each
/// block it names, so that one block that several programs elaborate is
/// mutated once, and two blocks that differ only in what they import or
/// state are not taken for one. A block's
/// print is found once a run, after those of the blocks it imports, by a
/// stack of its own: O(the occurrences of the blocks reached).
fn fingerprint(block: &Arc<Block>, others: &Others, prints: &Mutex<Prints>) -> u64 {
    let address = |block: &Arc<Block>| Arc::as_ptr(block) as usize;
    let mut stack = vec![(Arc::clone(block), false)];
    while let Some((top, imports_done)) = stack.pop() {
        if prints.lock().unwrap().contains_key(&address(&top)) {
            continue;
        }
        if !imports_done {
            stack.push((Arc::clone(&top), true));
            stack.extend(top.imports().map(|import| (Arc::clone(import), false)));
            continue;
        }
        let imported: Map<usize, u64> = {
            let printed = prints.lock().unwrap();
            top.imports()
                .map(|import| (address(import), printed[&address(import)].1))
                .collect()
        };
        let mut hasher = DefaultHasher::new();
        let mut seen = |seen: copy::Seen<'_>| {
            format!("{:?}", seen.form).hash(&mut hasher);
            if let luminus_terms::Form::Mention(Target::Imported(import), _) = seen.form {
                let (block, member) = top.imported(import);
                imported[&address(block)].hash(&mut hasher);
                member.index().hash(&mut hasher);
            }
        };
        walk(&top, others, &mut seen);
        // What the block states of each member beside its terms, which
        // the changes to a whole member are made of.
        for member in top.members() {
            format!(
                "{:?} {:?} {:?} {:?}",
                top.declaration(member),
                top.stated(member),
                top.written(member),
                top.constructors(member)
            )
            .hash(&mut hasher);
        }
        let print = hasher.finish();
        prints
            .lock()
            .unwrap()
            .insert(address(&top), (Arc::clone(&top), print));
    }
    prints.lock().unwrap()[&address(block)].1
}

/// For each occurrence of a block, the occurrence a change there is
/// tried at: the nearest above it whose term stands at one place of the
/// block, so that the block with that term written again is the block
/// with the change (`luminus_kernel`, `tries.rs`). None at a root, or
/// where every term above is written at several places. A term with a
/// site below it is written once for each place; one with none is one
/// value wherever it stands. O(the occurrences).
fn tried_at(block: &Block, others: &Others) -> Vec<Option<usize>> {
    let mut seen: Vec<(Term, Option<usize>)> = Vec::new();
    let mut look = |seen_here: copy::Seen<'_>| {
        debug_assert_eq!(seen_here.at, seen.len());
        seen.push((seen_here.term, seen_here.parent));
    };
    walk(block, others, &mut look);
    let mut places: Map<Term, u32> = Map::default();
    for (term, _) in &seen {
        *places.entry(*term).or_default() += 1;
    }
    seen.iter()
        .map(|(_, parent)| {
            let mut above = *parent;
            while let Some(at) = above {
                if places[&seen[at].0] == 1 {
                    return Some(at);
                }
                above = seen[at].1;
            }
            None
        })
        .collect()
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
            if let Err(why) = shown(kernel, block, &change, others, limits, Proposer::Least) {
                fail(found, format!("{said} is refused ({why:?})"));
            }
        }
    }
    // A binder read only where nothing runs, held `ghost`, is admitted:
    // the converse of `Ghost` (`mutants.rs`, `ghost_stands`).
    if options.wants(Operator::Ghost) {
        for (member, binder) in mutants::ghost_stands(block, others) {
            let change = Change::MarkMember {
                member,
                binder,
                mark: Some(luminus_terms::Class::Ghost),
            };
            if let Err(why) = shown(
                kernel,
                block,
                &change,
                others,
                Limits::default(),
                Proposer::Least,
            ) {
                fail(
                    found,
                    format!(
                        "a binder read only where nothing runs, held ghost, is refused ({why:?}): {change:?}"
                    ),
                );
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
        let verdict = shown(
            kernel,
            block,
            &Change::Nothing,
            others,
            at_no_step,
            Proposer::Least,
        );
        record(found, Operator::Bound, &[verdict]);
        if verdict != Err(Wrong::Bound(luminus_kernel::Budget::Steps)) {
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
            Proposer::Least,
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
            Proposer::Lowered(&lowered),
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
/// a shortcut stands in for it, so a run that names the oracle leaves it
/// to the run that closes a phase.
///
/// A mutant whose change has a place to be tried at is tried there, in
/// one walk of the block for the run (`try_in_place`); one refused there
/// is refused, and the rest are checked whole. A mutant chosen as
/// evidence (`select`) is checked whole too, and the two answers must
/// be the same.
fn mutate(unit: &Unit, run: Range<usize>, options: &Options, found: &mut Found) {
    let Unit {
        program,
        block,
        print,
        kernel,
        others,
        mutants,
        evidence,
        tried_at,
        ..
    } = unit;
    let limits: &[Limits] = match options.tunings {
        Tunings::All => &[Limits::default(), plain()],
        Tunings::Commit => &[Limits::default()],
    };
    let evidence = &evidence[run.clone()];
    let mutants = &mutants[run];
    let answers: Vec<Vec<Option<Tried>>> = limits
        .iter()
        .map(
            |limits| match tried(kernel, block, others, tried_at, mutants, *limits) {
                Ok(answers) => answers,
                Err(why) => {
                    found.failures.push(format!(
                        "{program}, block {print:x}: its copy with the terms tried in place {why}"
                    ));
                    vec![None; mutants.len()]
                }
            },
        )
        .collect();
    for (index, (mutant, &evidence)) in mutants.iter().zip(evidence).enumerate() {
        let verdicts: Vec<_> = limits
            .iter()
            .zip(&answers)
            .map(|(limits, answers)| {
                let answer = answers[index];
                *found.tries.entry(format!("{answer:?}")).or_default() += 1;
                let whole = || shown(kernel, block, &mutant.change, others, *limits, Proposer::Least);
                match answer {
                    Some(Tried::Refused(reason)) => {
                        if evidence {
                            let verdict = whole();
                            if verdict != Err(reason) {
                                found.failures.push(format!(
                                    "{program}, block {print:x}: a mutant tried in place is refused for {reason:?}, and checked whole it answers {verdict:?}: {:?}, {:?}{}",
                                    mutant.operator,
                                    mutant.change,
                                    place(block, &mutant.change, others),
                                ));
                            }
                        }
                        Err(reason)
                    }
                    _ => whole(),
                }
            })
            .collect();
        record(found, mutant.operator, &verdicts);
        // A mutant of each kind refused for its levels is shown again
        // with ranks that lie: it closes a cycle, or asks what no level
        // can be, and no ranks make either stand.
        if evidence && verdicts[0] == Err(Wrong::Level) && options.wants(Operator::Agreeing) {
            let verdict = shown(
                kernel,
                block,
                &mutant.change,
                others,
                Limits::default(),
                Proposer::Agreeing,
            );
            record(found, Operator::Agreeing, &[verdict]);
            if verdict.is_ok() {
                found.failures.push(format!(
                    "{program}, block {print:x}: a mutant refused for its levels is admitted with every rank at the highest: {:?}, {:?}{}",
                    mutant.operator,
                    mutant.change,
                    place(block, &mutant.change, others),
                ));
            }
        }
        // Every mutant refused for its levels is shown again with ranks
        // that tie nothing: the check of the table reads the links itself,
        // so it refuses the mutant all the same.
        if verdicts[0] == Err(Wrong::Level) && options.wants(Operator::Untied) {
            let verdict = shown(
                kernel,
                block,
                &mutant.change,
                others,
                Limits::default(),
                Proposer::Untied,
            );
            record(found, Operator::Untied, &[verdict]);
            if verdict.is_ok() {
                found.failures.push(format!(
                    "{program}, block {print:x}: a mutant refused for its levels is admitted with ranks that tie nothing: {:?}, {:?}{}",
                    mutant.operator,
                    mutant.change,
                    place(block, &mutant.change, others),
                ));
            }
        }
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

/// What the tries of a run of mutants answer, in one admission of the
/// block: none for a mutant with no place to be tried at.
fn tried(
    kernel: &Kernel,
    block: &Arc<Block>,
    others: &Others,
    tried_at: &[Option<usize>],
    mutants: &[Mutant],
    limits: Limits,
) -> Result<Vec<Option<Tried>>, String> {
    let mut answers = vec![None; mutants.len()];
    let open: Vec<(usize, usize)> = mutants
        .iter()
        .enumerate()
        .filter_map(|(index, mutant)| match mutant.change {
            Change::Term { at, .. } => tried_at[at].map(|place| (index, place)),
            _ => None,
        })
        .collect();
    let tries: Vec<(usize, Change)> = open
        .iter()
        .map(|&(index, place)| (place, mutants[index].change.clone()))
        .collect();
    let tried = try_in_place(kernel, block, others, &tries, limits)?;
    for ((index, _), answer) in open.into_iter().zip(tried) {
        answers[index] = Some(answer);
    }
    Ok(answers)
}

/// What a kernel beside the first answers of each try, in one admission
/// of a copy of the block with the term of each try written beside it:
/// the copy must be admitted, as the copy of the block is.
fn try_in_place(
    kernel: &Kernel,
    block: &Arc<Block>,
    others: &Others,
    tries: &[(usize, Change)],
    limits: Limits,
) -> Result<Vec<Tried>, String> {
    if tries.is_empty() {
        return Ok(Vec::new());
    }
    let (builder, written) = copy_trying(block, others, tries);
    let kept: Vec<Term> = written
        .iter()
        .flat_map(|&(at, alternative)| [at, alternative])
        .collect();
    let (frozen, kept) = builder
        .freeze_keeping(&kept)
        .map_err(|error| format!("does not freeze ({error:?})"))?;
    let pairs: Vec<(Term, Term)> = kept.chunks(2).map(|pair| (pair[0], pair[1])).collect();
    let mut beside = kernel.beside_within(limits);
    let (own, by_block) = (rows_stated(block), RowsByBlock::default());
    let rows = RowsInForce::new(&own, &by_block, &[]);
    let (shown, answers) = beside.admit_trying(frozen, rows, LeastRanks::new(limits), &pairs);
    match shown.admitted {
        Ok(_) => Ok(answers),
        Err(refused) => Err(format!("is refused ({:?})", refused.reason)),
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

/// Who finds the ranks a copy of a block is shown with.
#[derive(Clone, Copy)]
enum Proposer<'a> {
    /// The least ranks (`LeastRanks`).
    Least,
    /// The least ranks with one lowered (`Lowered`), which sets the flag
    /// where it lowers one.
    Lowered(&'a Arc<AtomicBool>),
    /// Yes to every fact and the highest rank for every level
    /// (`Agreeing`).
    Agreeing,
    /// The least ranks along the facts kept and the edges of the blocks
    /// read, through no link of two mentions made one: they tie nothing.
    Untied,
}

/// What a kernel beside the first answers of a copy of a block, with the
/// ranks a proposer gives.
fn shown(
    kernel: &Kernel,
    block: &Arc<Block>,
    change: &Change,
    others: &Others,
    limits: Limits,
    proposer: Proposer<'_>,
) -> Result<(), Wrong> {
    let builder = copy(block, change.clone(), others);
    let frozen = builder.freeze().map_err(|_| Wrong::Malformed)?;
    let mut beside = kernel.beside_within(limits);
    let ranks = LeastRanks::new(limits);
    // The rows its scope answered, as the block states them, but the one
    // a change leaves unanswered.
    let mut own = rows_stated(block);
    if let Change::Unanswered(unanswered) = *change {
        let mut row = 0;
        own.retain(|_, _| {
            row += 1;
            row - 1 != unanswered
        });
    }
    let by_block = RowsByBlock::default();
    let rows = RowsInForce::new(&own, &by_block, &[]);
    let shown = match proposer {
        Proposer::Least => beside.admit(frozen, rows, ranks),
        Proposer::Lowered(lowered) => beside.admit(
            frozen,
            rows,
            Lowered {
                ranks,
                lowered: Arc::clone(lowered),
            },
        ),
        Proposer::Agreeing => beside.admit(frozen, rows, Agreeing::default()),
        Proposer::Untied => beside.admit(frozen, rows, LeastRanks::through_no_link(limits)),
    };
    shown.admitted.map(|_| ()).map_err(|refused| refused.reason)
}

/// Ranks that answer yes to every fact and give every level named the
/// highest rank a table can hold: a proposer that lies. The walk then
/// keeps every fact the block asks, a cycle included, and the check of
/// the table is all that stands between the ranks and a cycle admitted.
/// The highest rank satisfies every fact of no step, so only the
/// arithmetic of a step at the top refuses the cycle.
#[derive(Default)]
struct Agreeing {
    named: Set<Vec<Site>>,
}

impl Ranks for Agreeing {
    fn holds(
        &mut self,
        _facts: &Facts<'_>,
        lower: Option<&[Site]>,
        _steps: u32,
        upper: Option<&[Site]>,
    ) -> Result<bool, Wrong> {
        self.named
            .extend([lower, upper].into_iter().flatten().map(<[Site]>::to_vec));
        Ok(true)
    }

    fn linked(
        &mut self,
        _facts: &Facts<'_>,
        _left: &[Site],
        _right: &[Site],
    ) -> Result<bool, Wrong> {
        Ok(true)
    }

    fn mark(&self) -> usize {
        0
    }

    fn undo(&mut self, _mark: usize) {}

    fn ranks(&self) -> Vec<(Vec<Site>, u32)> {
        self.named
            .iter()
            .map(|path| (path.clone(), u32::MAX))
            .collect()
    }
}

/// The ranks a proposer finds, with the first above zero of a sort of
/// the block itself one lower. The ranks found are the least, so such a
/// rank is forced by a fact, which the one lowered breaks. A rank of a
/// path is not lowered: one at what the block it reads gives is not
/// stated, and lowering it changes nothing.
struct Lowered {
    ranks: LeastRanks,
    lowered: Arc<AtomicBool>,
}

impl Ranks for Lowered {
    fn holds(
        &mut self,
        facts: &Facts<'_>,
        lower: Option<&[Site]>,
        steps: u32,
        upper: Option<&[Site]>,
    ) -> Result<bool, Wrong> {
        self.ranks.holds(facts, lower, steps, upper)
    }

    fn linked(&mut self, facts: &Facts<'_>, left: &[Site], right: &[Site]) -> Result<bool, Wrong> {
        self.ranks.linked(facts, left, right)
    }

    fn mark(&self) -> usize {
        self.ranks.mark()
    }

    fn undo(&mut self, mark: usize) {
        self.ranks.undo(mark);
    }

    fn ranks(&self) -> Vec<(Vec<Site>, u32)> {
        let mut ranks = self.ranks.ranks();
        // A path of one site is a sort of the block.
        if let Some(rank) = ranks
            .iter_mut()
            .find(|(path, rank)| *rank > 0 && path.len() == 1)
        {
            rank.1 -= 1;
            self.lowered.store(true, Ordering::Relaxed);
        }
        ranks
    }
}
