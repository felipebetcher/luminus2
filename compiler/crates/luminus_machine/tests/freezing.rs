//! Facts read whole: `wide.ml`'s programs of "facts read whole", each run
//! in many orders. Block 0's fact 2 is a set of bits that many rules add
//! to, read whole (`search/language.rs`, `Gathered`); its fact 3 is told
//! once (`Numbered`). Kinds 6, 7 and 8 add bits 1, 2 and 4; kind 4 is of a later
//! stage. A clean run is one that ends without the fault: every clean run
//! of a program ends alike.

#![feature(coroutine_trait)]

mod search;

use luminus_machine::{Ending, Fact, Fault, Machine};
use luminus_rules::Value;
use search::language::{self, Code, FIRST_BLOCK, Tree, asked};
use search::read::{Expression, Program, program_of};

/// How each run of a program may end.
#[derive(Debug, PartialEq)]
enum Expected {
    /// Clean in every order.
    Ends,
    /// At the fault in every order.
    Faults,
    /// At the fault in some orders, clean in the others.
    Either,
}

/// How a run ended: clean, with block 0's verdict and what Root holds of
/// its facts; or at the fault, with the fact that moved and whether one
/// space froze it and wrote it.
#[derive(Debug, PartialEq, Clone)]
enum Run {
    Clean {
        verdict: String,
        facts: Vec<(u32, u64)>,
        waited: Vec<String>,
    },
    Fault {
        form: u32,
    },
}

const WRITERS: &str = "(6 (tell (own 0 2) (lit 1) (ok 0))) \
                       (7 (tell (own 0 2) (lit 2) (ok 0))) \
                       (8 (tell (own 0 2) (lit 4) (ok 0)))";

/// The three writers, checked before `then`.
fn adds(then: &str) -> String {
    format!("(check 6 (lit 0) (check 7 (lit 0) (check 8 (lit 0) {then})))")
}

/// Fact 2 read whole, then `then` with it as the latest value.
fn whole(then: &str) -> String {
    format!("(ask (final (own 0 2)) {then} (ok 0))")
}

fn system(rules: &[(u32, String)]) -> &'static [(u32, Program)] {
    let rules: Vec<(u32, Program)> = rules
        .iter()
        .map(|(kind, text)| {
            let expression = Expression::read(text).unwrap_or_else(|error| panic!("{error}"));
            let program = program_of(&expression).unwrap_or_else(|error| panic!("{error}"));
            (*kind, program)
        })
        .collect();
    Box::leak(rules.into_boxed_slice())
}

fn rules(block: String, others: &str) -> Vec<(u32, String)> {
    let mut rules = vec![(FIRST_BLOCK, block)];
    let others = Expression::read(&format!("({WRITERS} {others})")).expect("rules");
    let Expression::List(others) = others else {
        unreachable!()
    };
    for rule in others {
        let Expression::List(parts) = rule else {
            unreachable!()
        };
        let kind = parts[0].to_string().parse().expect("a kind");
        rules.push((kind, parts[1].to_string()));
    }
    rules
}

/// One run of the system, in the order `seed` draws, or first in, first
/// out where there is none.
fn run(system: &'static [(u32, Program)], seed: Option<u64>) -> Run {
    let world = luminus_rules::Kept::new();
    let mut machine = Machine::conduct(language::language(system), &world, &[asked(FIRST_BLOCK)]);
    if let Some(seed) = seed {
        machine.draw_order(seed);
    }
    let ending = machine
        .run_checking(100_000, Machine::audit)
        .unwrap_or_else(|error| panic!("in the order of {seed:?}: {error}"));
    match ending {
        Ending::Faulted => {
            let Some(Fault::Moved {
                fact,
                frozen_in,
                written_in,
            }) = machine.fault()
            else {
                panic!("a run that faulted names a fact moved");
            };
            assert_eq!(
                machine.steps(frozen_in),
                machine.steps(written_in),
                "the try froze the set and the try's layer moved it"
            );
            let Fact::Owned { form, .. } = fact else {
                panic!("a block's fact is frozen")
            };
            Run::Fault {
                form: u64::of(form) as u32,
            }
        }
        Ending::Done => {
            let verdict = match machine.verdict(asked(FIRST_BLOCK)) {
                Some(Ok(value)) => format!("{:?}", Code::of(value).tree()),
                other => format!("{other:?}"),
            };
            let mut facts: Vec<(u32, u64)> = machine
                .root_facts()
                .into_iter()
                .filter_map(|(fact, value)| match fact {
                    Fact::Owned { form, .. } => match Code::of(value).tree() {
                        Tree::Number(n) => Some((u64::of(form) as u32, n)),
                        _ => None,
                    },
                    _ => None,
                })
                .collect();
            facts.sort();
            let waited = machine
                .failures()
                .iter()
                .map(|(_, failure)| format!("{failure:?}"))
                .collect();
            Run::Clean {
                verdict,
                facts,
                waited,
            }
        }
        Ending::Stopped => panic!("a run of a few steps stopped"),
    }
}

/// Every run of the program, in many orders: the clean ones end alike,
/// and the fault comes where `expected` says. Gives the clean ending.
fn check(name: &str, rules: Vec<(u32, String)>, expected: Expected) -> Option<Run> {
    let system = system(&rules);
    let runs: Vec<Run> = std::iter::once(None)
        .chain((1..=200).map(Some))
        .map(|seed| run(system, seed))
        .collect();
    let (faults, clean): (Vec<&Run>, Vec<&Run>) = runs
        .iter()
        .partition(|run| matches!(run, Run::Fault { .. }));
    for run in &clean {
        assert_eq!(*run, clean[0], "{name}: two clean runs end apart");
    }
    for fault in &faults {
        assert_eq!(**fault, Run::Fault { form: 2 }, "{name}: the set moved");
    }
    let found = match (faults.is_empty(), clean.is_empty()) {
        (true, false) => Expected::Ends,
        (false, true) => Expected::Faults,
        _ => Expected::Either,
    };
    assert_eq!(found, expected, "{name}: {runs:?}");
    clean.first().map(|run| (*run).clone())
}

#[test]
fn a_total_is_read_after_its_three_writers() {
    let ending = check(
        "a total read after three writers",
        rules(adds(&whole("(tell (own 0 3) (var 0) (ok 0))")), ""),
        Expected::Ends,
    );
    let Some(Run::Clean { facts, .. }) = ending else {
        unreachable!()
    };
    assert_eq!(facts, vec![(2, 7), (3, 7)], "the reader read every bit");
}

#[test]
fn a_write_after_the_freeze_that_changes_nothing_is_nothing() {
    let ending = check(
        "a write after the freeze that changes nothing",
        rules(adds(&whole("(tell (own 0 2) (lit 1) (ok 0))")), ""),
        Expected::Ends,
    );
    let Some(Run::Clean { facts, .. }) = ending else {
        unreachable!()
    };
    assert_eq!(facts, vec![(2, 7)]);
}

#[test]
fn a_write_after_the_freeze_that_moves_the_total_faults() {
    check(
        "a write after the freeze that moves the total",
        rules(adds(&whole("(tell (own 0 2) (lit 8) (ok 0))")), ""),
        Expected::Faults,
    );
}

#[test]
fn a_total_read_with_nothing_told_is_the_value_it_starts_from() {
    let ending = check(
        "a total read with nothing told: the value it starts from",
        rules(whole("(tell (own 0 3) (var 0) (ok 0))"), ""),
        Expected::Ends,
    );
    let Some(Run::Clean { facts, .. }) = ending else {
        unreachable!()
    };
    assert_eq!(facts, vec![(3, 0)], "the reader read the empty set");
}

#[test]
fn a_write_that_moves_a_total_frozen_at_its_start_faults() {
    check(
        "a write after a freeze at the value it starts from that moves it",
        rules(whole("(tell (own 0 2) (lit 8) (ok 0))"), ""),
        Expected::Faults,
    );
}

#[test]
fn a_write_from_a_check_the_total_wakes_faults() {
    check(
        "a write after the freeze, from a check the total wakes",
        rules(
            adds(&format!(
                "(check 9 (lit 0) {})",
                whole("(tell (own 0 3) (lit 1) (ok 0))")
            )),
            "(9 (ask (at-least (own 0 3) (lit 1)) (tell (own 0 2) (lit 8) (ok 0)) (ok 0)))",
        ),
        Expected::Faults,
    );
}

#[test]
fn a_write_beside_a_conflict_faults_where_it_goes_first() {
    let ending = check(
        "a write after the freeze beside a conflict",
        rules(
            adds(&whole("(check 9 (lit 0) (tell (own 0 2) (lit 8) (ok 0)))")),
            "(9 (tell (own 0 3) (lit 1) (tell (own 0 3) (lit 2) (ok 0))))",
        ),
        Expected::Either,
    );
    let Some(Run::Clean { verdict, facts, .. }) = ending else {
        unreachable!()
    };
    assert_eq!(verdict, "Number(0)", "the conflict refuses the block");
    assert!(facts.is_empty());
}

#[test]
fn a_trial_reads_whole_the_total_of_its_frame_and_its_own() {
    let ending = check(
        "a trial reads whole the total of its frame and its own",
        rules(
            "(check 6 (lit 0) (check 4 (lit 0) (ok 1)))".to_string(),
            &format!(
                "(4 (attempt (tell (own 0 2) (lit 2) {}) (ok 0) (ok 0)))",
                whole("(tell (own 0 3) (var 0) (ok 0))")
            ),
        ),
        Expected::Ends,
    );
    let Some(Run::Clean { verdict, facts, .. }) = ending else {
        unreachable!()
    };
    assert_eq!(verdict, "Number(2)", "the block answers 1");
    assert_eq!(facts, vec![(2, 3), (3, 3)], "the trial read bits 1 and 2");
}

#[test]
fn a_total_read_waits_for_its_spaces_choices() {
    let ending = check(
        "a total read in a try's body, beside a choice of the try: chosen first",
        rules(
            format!("(check 6 (lit 0) (check 4 (lit 0) {}))", whole("(ok 0)")),
            "(4 (tell (own 0 2) (lit 2) (ok 0)))",
        ),
        Expected::Ends,
    );
    let Some(Run::Clean {
        verdict,
        waited,
        facts,
        ..
    }) = ending
    else {
        unreachable!()
    };
    assert_eq!(
        verdict, "Number(1)",
        "the body reads the total and answers 0"
    );
    assert!(waited.is_empty(), "{waited:?}");
    assert_eq!(facts, vec![(2, 3)], "the total holds the choice's bit");
}

/// Not among `wide.ml`'s: the reader stands in an attempt inside the try,
/// which the read keeps from settling; the try freezes the set for it.
#[test]
fn a_reader_inside_an_attempt_is_answered_by_the_space_around() {
    let ending = check(
        "a total read inside an attempt of the try",
        rules(
            adds(
                "(attempt (ask (final (own 0 2)) (ok 1) (ok 0)) (tell (own 0 3) (var 0) (ok 0)) (ok 0))",
            ),
            "",
        ),
        Expected::Ends,
    );
    let Some(Run::Clean { facts, .. }) = ending else {
        unreachable!()
    };
    assert_eq!(facts, vec![(2, 7), (3, 1)]);
}

#[test]
fn a_total_told_in_attempts_inside_the_try_is_joined_as_each_is_kept() {
    let ending = check(
        "a total told in attempts inside the try, each joined as it is kept",
        rules(
            format!(
                "(check 20 (lit 0) (check 21 (lit 0) (check 22 (lit 0) {})))",
                whole("(tell (own 0 3) (var 0) (ok 0))")
            ),
            "(20 (attempt (tell (own 0 2) (lit 1) (ok 0)) (ok 0) (ok 0))) \
             (21 (attempt (tell (own 0 2) (lit 2) (ok 0)) (ok 0) (ok 0))) \
             (22 (attempt (tell (own 0 2) (lit 4) (ok 0)) (ok 0) (ok 0)))",
        ),
        Expected::Ends,
    );
    let Some(Run::Clean { facts, .. }) = ending else {
        unreachable!()
    };
    assert_eq!(facts, vec![(2, 7), (3, 7)], "the reader read every bit");
}

#[test]
fn a_total_told_in_an_attempt_that_fails_goes_with_it() {
    let ending = check(
        "a total told in an attempt that fails: it goes with the attempt",
        rules(
            format!(
                "(attempt (tell (own 0 2) (lit 8) (refuse 1)) (ok 0) {})",
                adds(&whole("(tell (own 0 3) (var 0) (ok 0))"))
            ),
            "",
        ),
        Expected::Ends,
    );
    let Some(Run::Clean { facts, .. }) = ending else {
        unreachable!()
    };
    assert_eq!(facts, vec![(2, 7), (3, 7)], "bit 8 went with the attempt");
}

#[test]
fn a_total_told_and_read_whole_in_one_attempt_faults() {
    check(
        "a total told in an attempt and read whole in it: the try freezes it without, and the keep moves it",
        rules(
            format!(
                "(attempt (tell (own 0 2) (lit 1) {}) (ok 0) (ok 0))",
                whole("(ok 1)")
            ),
            "",
        ),
        Expected::Faults,
    );
}
