//! The reference: the programs the model's search runs, and what the
//! model says of each (`reference/README.md`). The engine must end each
//! as the model does, and count what the model counts.

#![feature(coroutines, coroutine_clone, type_alias_impl_trait)]

#[path = "reference/language.rs"]
mod language;
/// The same language at another path, so every kind of it has another
/// name (`a_moved_language_counts_alike`).
#[path = "reference/language.rs"]
#[allow(
    dead_code,
    reason = "only its listing is run, beside the language's own"
)]
#[allow(
    clippy::duplicate_mod,
    reason = "the one file at a second path is what the test moves"
)]
mod moved;
#[path = "reference/read.rs"]
mod read;

use language::{Block, Error, Kind, Tried, Value, World};
use luminus_machine::{Ending as Ended, Fault, Machine};
use luminus_rules::Refusal;
use read::{Case, Ending, Explanation, Mark, Met, Root, Verdict};

/// The steps a program may take: far past what any of the reference
/// takes, so a run it stops is a finding.
const LIMIT: u64 = 1 << 20;

/// The orders drawn beside the engine's own.
const SEEDS: [u64; 3] = [7, 1013, 65_537];

/// Every program reads, has its model, and its mark is what the model
/// says of block 0: the files are one reference, and a program and its
/// model never drift apart.
#[test]
fn every_program_has_its_model() {
    let cases = match read::cases() {
        Ok(cases) => cases,
        Err(errors) => panic!("the reference does not read:\n{}", errors.join("\n")),
    };
    assert!(cases.len() >= 190, "{} programs read", cases.len());
    let mut differing = Vec::new();
    for case in &cases {
        let block = match &case.model.ending {
            Ending::Fault(_) => None,
            Ending::Ends { verdicts, .. } => verdicts.iter().find(|(b, _)| *b == 0).map(|(_, v)| v),
        };
        let agrees = match (&case.program.mark, block) {
            (Mark::Fault, None) => true,
            (Mark::Answer(expected), Some(Verdict::Answer(found))) => expected == found,
            (Mark::Refused, Some(Verdict::Refused | Verdict::RefusedBy(_))) => true,
            (Mark::Undecided, Some(Verdict::Undecided)) => true,
            _ => false,
        };
        if !agrees {
            differing.push(format!(
                "{}: marked {:?}, the model ends {:?}",
                case.path.display(),
                case.program.mark,
                case.model.ending
            ));
        }
        let error = match &case.model.explanation {
            Explanation::Blocks(blocks) => blocks
                .iter()
                .find(|(b, _)| *b == 0)
                .map_or(&[][..], |(_, explained)| &explained.error[..]),
            Explanation::Fault(_) => &[][..],
        };
        for root in &case.program.roots {
            if !error.contains(root) {
                differing.push(format!(
                    "{}: marked the root {root:?}, the model's error is {error:?}",
                    case.path.display()
                ));
            }
        }
    }
    assert!(
        differing.is_empty(),
        "marks the model does not keep:\n{}",
        differing.join("\n")
    );
}

/// Every program the Rust can write ends, in the engine's order and in
/// each order drawn, as the model says every order ends: each block's
/// verdict, or the fault, and each fact Root holds.
#[test]
fn every_program_ends_as_the_model_says() {
    each_order(
        "programs the engine ends otherwise than the model",
        |case, world, machine, ended| ends_as_modelled(case, world, machine, ended),
    );
}

/// Every refused block explains, in the engine's order and in each order
/// drawn, as the model says: the world is told each of its roots once,
/// and its verdict carries one of them.
#[test]
fn every_refused_block_explains_as_the_model() {
    each_order(
        "refused blocks the engine explains otherwise than the model",
        |case, world, machine, _| {
            let Ending::Ends { verdicts, .. } = &case.model.ending else {
                return Ok(());
            };
            for (block, _) in verdicts {
                error_is_modelled(case, world, *block, verdict_of(case, machine, *block))?;
            }
            Ok(())
        },
    );
}

/// Runs every program the Rust can write, and `PROGRAM` chooses, in the
/// engine's order and in each order drawn, and checks each run with
/// `check`; then that the world was told each root the model gives.
fn each_order(
    finding: &str,
    check: impl for<'w> Fn(
        &Case,
        &'w World,
        &Machine<'w, World, language::Listing<'w>>,
        Ended,
    ) -> Result<(), String>,
) {
    let cases = read::cases().unwrap_or_else(|errors| panic!("{}", errors.join("\n")));
    let roots = finding.starts_with("refused");
    let mut differing = Vec::new();
    for case in cases {
        if language::writable(&case.program).is_err() || !chosen(&case) {
            continue;
        }
        let path = case.path.display().to_string();
        for seed in std::iter::once(None).chain(SEEDS.map(Some)) {
            let world = World::new(case.program.clone());
            let checked = {
                let blocks = language::blocks(&world);
                let mut machine = Machine::conduct(language::listing(), &world, &blocks);
                if let Some(seed) = seed {
                    machine.draw_order(seed);
                }
                let ended = machine.run(LIMIT);
                check(&case, &world, &machine, ended)
            };
            let checked = if roots {
                checked.and_then(|()| every_root_reported(&case, world.into_errors()))
            } else {
                checked
            };
            if let Err(why) = checked {
                differing.push(format!("{path}, order {seed:?}: {why}"));
            }
        }
    }
    assert!(differing.is_empty(), "{finding}:\n{}", differing.join("\n"));
}

/// The verdict of block `block`, asked as the program poses it.
fn verdict_of<'w, R: luminus_rules::Rules<'w, World>>(
    case: &Case,
    machine: &Machine<'w, World, R>,
    block: u32,
) -> Option<Result<Value, Refusal>> {
    let tried = case
        .program
        .rules
        .iter()
        .any(|rule| rule.code == 10 + block && matches!(rule.run, read::Run::Try(_)));
    if tried {
        machine.verdict(Tried(block))
    } else {
        machine.verdict(Block(block))
    }
}

/// Whether the case is run: every case, or those whose path holds what
/// `PROGRAM` says, to run one program while working on it.
fn chosen(case: &Case) -> bool {
    std::env::var("PROGRAM")
        .ok()
        .is_none_or(|only| case.path.display().to_string().contains(&only))
}

/// The states a run of every order may reach before it is cut: past the
/// model's largest, so a run cut is a finding.
const STATES: u64 = 1 << 16;

/// Every program the Rust can write reaches, in every order, as many
/// states as the model's search, alike states one, and counts the same
/// meetings, equations, part holes and barriers over them
/// (`reference/README.md`, what is counted).
#[test]
fn every_program_counts_as_the_model() {
    let cases = read::cases().unwrap_or_else(|errors| panic!("{}", errors.join("\n")));
    let mut differing = Vec::new();
    for case in cases {
        if language::writable(&case.program).is_err() {
            continue;
        }
        if !chosen(&case) {
            continue;
        }
        let world = World::new(case.program.clone());
        let blocks = language::blocks(&world);
        let mut machine = Machine::conduct(language::listing(), &world, &blocks);
        let reached = machine.every_order(STATES);
        let expected = case.model.counts;
        let found = read::Counts {
            states: u32::try_from(reached.states).expect("fewer than 2^32 states"),
            meetings: u32::try_from(reached.meetings).expect("fewer than 2^32 meetings"),
            equations: u32::try_from(reached.equations).expect("fewer than 2^32 equations"),
            parts: u32::try_from(reached.parts).expect("fewer than 2^32 parts"),
            barriers: u32::try_from(reached.barriers).expect("fewer than 2^32 barriers"),
        };
        if reached.cut || found != expected {
            differing.push(format!(
                "{}: {found:?}{}, the model {expected:?}",
                case.path.display(),
                if reached.cut { " (cut)" } else { "" }
            ));
        }
    }
    assert!(
        differing.is_empty(),
        "programs the engine counts otherwise than the model:\n{}",
        differing.join("\n")
    );
}

fn fault_name(fault: Fault) -> &'static str {
    match fault {
        Fault::FedBack(_) => "FedBack",
        Fault::OneHoleTwoUnknowns(_) => "OneHoleTwoUnknowns",
        Fault::Unmeasured(_) => "Unmeasured",
        Fault::Alike(..) => "Alike",
    }
}

/// Whether the run ended as the model says of `case`; else what differs.
fn ends_as_modelled<'w, R: luminus_rules::Rules<'w, World>>(
    case: &Case,
    world: &'w World,
    machine: &Machine<'w, World, R>,
    ended: Ended,
) -> Result<(), String> {
    match (&case.model.ending, ended) {
        (_, Ended::Stopped) => Err("stopped at the limit of steps".to_string()),
        (_, Ended::Unexplained) => Err("its explanation stopped at the limit of steps".to_string()),
        (Ending::Fault(faulted), Ended::Faulted) => {
            let fault = machine.fault();
            let found = fault.map(fault_name);
            if found != Some(faulted.name.as_str()) {
                return Err(format!("the fault {found:?}, not {}", faulted.name));
            }
            match (&faulted.moved, fault) {
                (Some(expected), Some(Fault::FedBack(owned))) => {
                    let named = language::fact_number(owned);
                    if named == Some(*expected) {
                        Ok(())
                    } else {
                        Err(format!("FedBack names the fact {named:?}, not {expected}"))
                    }
                }
                (Some(expected), other) => {
                    Err(format!("the fault {other:?}, where fact {expected} moved"))
                }
                _ => Ok(()),
            }
        }
        (Ending::Fault(faulted), Ended::Done) => {
            Err(format!("no fault, where the model faults {}", faulted.name))
        }
        (Ending::Ends { .. }, Ended::Faulted) => {
            Err(format!("the fault {:?}", machine.fault().map(fault_name)))
        }
        (
            Ending::Ends {
                verdicts, facts, ..
            },
            Ended::Done,
        ) => {
            for (block, expected) in verdicts {
                let found = verdict_of(case, machine, *block);
                if !verdict_is(world, expected, found) {
                    return Err(format!("block {block} ends {found:?}, not {expected:?}"));
                }
            }
            let mut held: Vec<(u32, Value)> = machine
                .facts()
                .into_iter()
                .filter_map(|(owned, value)| language::fact_value(owned, value))
                .collect();
            held.sort_by_key(|(fact, _)| *fact);
            let expected: Option<Vec<(u32, Value)>> = facts
                .iter()
                .map(|(fact, term)| world.written(term).map(|v| (*fact, v)))
                .collect();
            match expected {
                Some(expected) if expected != held => {
                    Err(format!("Root holds the facts {held:?}, not {expected:?}"))
                }
                _ => Ok(()),
            }
        }
    }
}

/// Whether a block's verdict is the model's. A value with a hole in it
/// is read by the model by what its maker said, which the face does not
/// give: such an answer is taken as the model's.
fn verdict_is(world: &World, expected: &Verdict, found: Option<Result<Value, Refusal>>) -> bool {
    match (expected, found) {
        (Verdict::Undecided, None) => true,
        (Verdict::Answer(term), Some(Ok(value))) => {
            world.written(term).is_none_or(|expected| expected == value)
        }
        (Verdict::Refused, Some(Err(refusal))) => {
            matches!(refusal, Refusal::TakenBack(_)) || world.error(refusal).is_some()
        }
        (Verdict::RefusedBy(term), Some(Err(refusal))) => world
            .written(term)
            .is_some_and(|expected| refusal.data::<Value>() == Some(expected)),
        _ => false,
    }
}

/// Whether a block refused with an error was refused with one of the
/// roots the model gives it, and a block the model gives roots is refused
/// with one. Which of them its verdict carries the world decides, of the
/// roots it is told (`Runs::fault`).
fn error_is_modelled(
    case: &Case,
    world: &World,
    block: u32,
    found: Option<Result<Value, Refusal>>,
) -> Result<(), String> {
    let Explanation::Blocks(blocks) = &case.model.explanation else {
        return Ok(());
    };
    let roots = blocks
        .iter()
        .find(|(b, _)| *b == block)
        .map_or(&[][..], |(_, explained)| &explained.roots[..]);
    let error = match found {
        Some(Err(refusal)) => world.error(refusal),
        _ => None,
    };
    match (error, roots) {
        (None, []) => Ok(()),
        (Some(error), roots) if roots.iter().any(|root| is_root(error, root)) => Ok(()),
        (error, roots) => Err(format!(
            "block {block} refused with the error {error:?}, where the model's roots are {roots:?}"
        )),
    }
}

/// Whether the world was told each root of each refused block, once
/// (`Runs::fault`; `engine.md` section 10, "What reports on its own").
fn every_root_reported(case: &Case, reported: Vec<Error>) -> Result<(), String> {
    let Explanation::Blocks(blocks) = &case.model.explanation else {
        return Ok(());
    };
    let mut unmatched = reported.clone();
    let mut missing = Vec::new();
    for root in blocks.iter().flat_map(|(_, explained)| &explained.roots) {
        match unmatched.iter().position(|error| is_root(error, root)) {
            Some(at) => {
                unmatched.remove(at);
            }
            None => missing.push(root),
        }
    }
    if missing.is_empty() && unmatched.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "the roots {missing:?} were not reported, and {unmatched:?} were reported of none"
        ))
    }
}

/// Whether the engine's error is the model's root: what met, and the
/// statements of its places, a run of no place left out.
fn is_root(error: &Error, root: &Root) -> bool {
    let met = match &root.met {
        Met::Clash(fact) => Kind::Clash(*fact),
        Met::Unequal => Kind::Unequal,
        Met::Unmet => Kind::Unmet,
        Met::Cycle => Kind::Cycle,
        Met::Stuck => Kind::Stuck,
        Met::Unanswered(code, _) => Kind::Unanswered(*code),
        Met::GivenUp => Kind::GivenUp,
    };
    let mut places: Vec<u32> = root.places.iter().flatten().copied().collect();
    places.sort_unstable();
    places.dedup();
    error.met == met && error.places == places
}

/// The language moved to another path, every kind of it named otherwise,
/// reaches in every order the states it reaches where it stands, and
/// counts the same over them: no order the engine takes reads a name,
/// and where two kinds tie, the listing's order decides.
#[test]
fn a_moved_language_counts_alike() {
    let cases = read::cases().unwrap_or_else(|errors| panic!("{}", errors.join("\n")));
    let mut differing = Vec::new();
    for case in cases {
        if language::writable(&case.program).is_err() || !chosen(&case) {
            continue;
        }
        let here = {
            let world = World::new(case.program.clone());
            let blocks = language::blocks(&world);
            let reached =
                Machine::conduct(language::listing(), &world, &blocks).every_order(STATES);
            (
                reached.states,
                reached.meetings,
                reached.equations,
                reached.parts,
                reached.barriers,
                reached.cut,
            )
        };
        let there = {
            let world = moved::World::new(case.program.clone());
            let blocks = moved::blocks(&world);
            let reached = Machine::conduct(moved::listing(), &world, &blocks).every_order(STATES);
            (
                reached.states,
                reached.meetings,
                reached.equations,
                reached.parts,
                reached.barriers,
                reached.cut,
            )
        };
        if here != there {
            differing.push(format!(
                "{}: {here:?} where it stands, {there:?} moved",
                case.path.display()
            ));
        }
    }
    assert!(
        differing.is_empty(),
        "programs a moved language runs otherwise:\n{}",
        differing.join("\n")
    );
}
