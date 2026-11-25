//! The reference: the programs the model's search runs, and what the
//! model says of each (`reference/README.md`). The engine must end each
//! as the model does, and count what the model counts.

#![feature(coroutines, coroutine_clone)]

#[path = "reference/language.rs"]
mod language;
#[path = "reference/read.rs"]
mod read;

use language::{Block, Tried, Value, World};
use luminus_machine::{Ending as Ended, Fault, Machine};
use luminus_rules::Refusal;
use read::{Case, Ending, Mark, Verdict};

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
    let cases = read::cases().unwrap_or_else(|errors| panic!("{}", errors.join("\n")));
    let mut differing = Vec::new();
    for case in cases {
        if language::writable(&case.program).is_err() {
            continue;
        }
        let path = case.path.display().to_string();
        let world = World::new(case.program.clone());
        for seed in std::iter::once(None).chain(SEEDS.map(Some)) {
            let blocks = language::blocks(&world);
            let mut machine = Machine::conduct(language::listing(), &world, &blocks);
            if let Some(seed) = seed {
                machine.draw_order(seed);
            }
            let ended = machine.run(LIMIT);
            if let Err(why) = ends_as_modelled(&case, &world, &machine, ended) {
                differing.push(format!("{path}, order {seed:?}: {why}"));
            }
        }
    }
    assert!(
        differing.is_empty(),
        "programs the engine ends otherwise than the model:\n{}",
        differing.join("\n")
    );
}

fn fault_name(fault: Fault) -> &'static str {
    match fault {
        Fault::FedBack(_) => "FedBack",
        Fault::TwoHeads { .. } => "TwoHeads",
        Fault::OneHoleTwoUnknowns(_) => "OneHoleTwoUnknowns",
        Fault::Twice(_) => "Twice",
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
        (Ending::Fault(name), Ended::Faulted) => {
            let found = machine.fault().map(fault_name);
            if found == Some(name.as_str()) {
                Ok(())
            } else {
                Err(format!("the fault {found:?}, not {name}"))
            }
        }
        (Ending::Fault(name), Ended::Done) => {
            Err(format!("no fault, where the model faults {name}"))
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
                let found =
                    if case.program.rules.iter().any(|rule| {
                        rule.code == 10 + block && matches!(rule.run, read::Run::Try(_))
                    }) {
                        machine.verdict(Tried(*block))
                    } else {
                        machine.verdict(Block(*block))
                    };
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
        (Verdict::Refused, Some(Err(Refusal::TakenBack(_)))) => true,
        (Verdict::RefusedBy(term), Some(Err(refusal))) => world
            .written(term)
            .is_some_and(|expected| refusal.data::<Value>() == Some(expected)),
        _ => false,
    }
}
