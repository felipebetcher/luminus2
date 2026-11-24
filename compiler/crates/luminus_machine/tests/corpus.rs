//! The machine against Machine.v, on the corpus of the search.

#![feature(coroutine_trait)]

mod search;

use luminus_machine::Machine;
use search::language::{self, FIRST_BLOCK, asked};
use search::read::{Case, Expression, Program, Question};

const CORPUS: &str = include_str!("corpus/quick.txt");

/// Whether no rule asks or checks a question that assumes something of
/// itself (2) or every contribution (3, which asks 2): a program
/// `ends_alike_unrounded` covers.
fn unrounded(program: &Program) -> bool {
    let rounded = |kind: &u32| matches!(kind, 2 | 3 | 25 | 26 | 40..=49);
    match program {
        Program::Answer(_)
        | Program::Refused
        | Program::Refuse(_)
        | Program::Give(_)
        | Program::RefuseOf(_) => true,
        Program::Ask(question, then, otherwise) => {
            !matches!(question, Question::Ruled(kind) | Question::RuledOnSlot(kind) | Question::RuledAt(kind, _) if rounded(kind))
                && unrounded(then)
                && unrounded(otherwise)
        }
        Program::Tell(_, _, then) => unrounded(then),
        Program::Check(kind, _, then)
        | Program::CheckOnSlot(kind, _, then)
        | Program::CheckAt(kind, _, _, then) => !rounded(kind) && unrounded(then),
        Program::Same(_, _, then, otherwise) => unrounded(then) && unrounded(otherwise),
        Program::DefineOr(_, body, then, otherwise) => {
            unrounded(body) && unrounded(then) && unrounded(otherwise)
        }
        Program::Attempt(body, then, otherwise) => {
            unrounded(body) && unrounded(then) && unrounded(otherwise)
        }
        Program::Define(_, body, then) | Program::Put(_, body, then) => {
            unrounded(body) && unrounded(then)
        }
    }
}

fn cases() -> impl Iterator<Item = (usize, &'static str, Case)> {
    CORPUS.lines().enumerate().map(|(number, line)| {
        (
            number + 1,
            line,
            Case::read(line).unwrap_or_else(|error| panic!("line {}: {error}", number + 1)),
        )
    })
}

#[test]
fn every_case_reads_and_prints_back_as_it_was() {
    let mut count = 0;
    for (number, line, case) in cases() {
        assert_eq!(case.expression().to_string(), line, "line {number}");
        count += 1;
    }
    assert_eq!(count, 4780);
}

fn tagged(head: &str, items: Vec<Expression>) -> String {
    Expression::List(
        std::iter::once(Expression::Word(head.to_string()))
            .chain(items)
            .collect(),
    )
    .to_string()
}

/// Runs the cases `chosen` takes, and gives how many ran and how each that
/// differs from Machine.v differs.
fn compare(
    chosen: impl Fn(&Case) -> bool,
    remembers: bool,
    seed: Option<u64>,
) -> (usize, Vec<String>, u64) {
    let mut taken = 0;
    let mut ran = 0;
    let mut differ = Vec::new();
    for (number, _, case) in cases() {
        if !chosen(&case) {
            continue;
        }
        ran += 1;
        let system: &'static [(u32, Program)] = Box::leak(case.rules.clone().into_boxed_slice());
        let world = luminus_rules::Kept::new();
        let blocks: Vec<_> = (0..case.verdicts.len() as u32)
            .map(|block| asked(FIRST_BLOCK + block))
            .collect();
        let mut machine = Machine::conduct(language::language(system), &world, &blocks);
        machine.remembers(remembers);
        if let Some(seed) = seed {
            machine.draw_order(seed);
        }
        let written = language::run(&mut machine, blocks.len() as u32);
        taken += machine.answers_taken();
        let mut wrong = Vec::new();
        if tagged("verdicts", written.verdicts.clone())
            != tagged("verdicts", case.verdicts_expression())
        {
            wrong.push("verdicts");
        }
        if tagged("owned", written.owned.clone()) != tagged("owned", case.owned.clone()) {
            wrong.push("owned");
        }
        if let Some(waited) = &case.waited
            && tagged("waited", written.waited.clone()) != tagged("waited", waited.clone())
        {
            wrong.push("waited");
        }
        if let Some(met) = &case.met
            && tagged("met", written.met.clone()) != tagged("met", met.clone())
        {
            wrong.push("met");
        }
        if !wrong.is_empty() {
            differ.push(format!(
                "line {number}: {}\n  machine: {} {} {} {}",
                wrong.join(", "),
                tagged("verdicts", written.verdicts),
                tagged("owned", written.owned),
                tagged("waited", written.waited),
                tagged("met", written.met)
            ));
        }
    }
    (ran, differ, taken)
}

#[test]
fn the_unrounded_cases_end_as_machine_v_ends_them() {
    let (ran, differ, _) = compare(
        |case| case.rules.iter().all(|(_, program)| unrounded(program)),
        false,
        None,
    );
    println!("{ran} unrounded cases, {} differ", differ.len());
    for line in differ.iter().take(8) {
        println!("{line}");
    }
    assert!(differ.is_empty());
}

#[test]
fn every_case_ends_as_machine_v_ends_it() {
    let (ran, differ, _) = compare(|_| true, false, None);
    println!("{ran} cases, {} differ", differ.len());
    for line in differ.iter().take(6) {
        println!("{line}");
    }
    assert!(differ.is_empty());
}

/// Taking an answer again is doing its run again: every case ends as it
/// does with no answer kept.
#[test]
fn every_case_ends_alike_with_answers_kept() {
    let (ran, differ, taken) = compare(|_| true, true, None);
    println!(
        "{ran} cases with answers kept, {taken} answers taken, {} differ",
        differ.len()
    );
    for line in differ.iter().take(6) {
        println!("{line}");
    }
    assert!(taken > 0, "the corpus takes answers again");
    assert!(differ.is_empty());
}

/// Every order ends alike: the cases in orders drawn from a few seeds, one
/// step at a time, end as Machine.v ends them.
#[test]
fn every_case_ends_alike_in_drawn_orders() {
    for seed in 1..=3 {
        let (ran, differ, _) = compare(|_| true, true, Some(seed));
        println!(
            "{ran} cases in the order of {seed}, {} differ",
            differ.len()
        );
        for line in differ.iter().take(6) {
            println!("{line}");
        }
        assert!(differ.is_empty());
    }
}
