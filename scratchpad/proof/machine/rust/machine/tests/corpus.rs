//! The machine against Machine.v, on the corpus of the search.

mod search;

use search::read::{Case, Program, Question};

const CORPUS: &str = include_str!("corpus/quick.txt");

/// Whether a rule asks or checks a question of a later stage (1, 4),
/// one that asks itself (2), or every contribution (3, which asks 2):
/// a program outside `ends_alike_plain`.
fn plain(program: &Program) -> bool {
    let later = |kind: &u32| matches!(kind, 1..=4);
    match program {
        Program::Answer(_) | Program::Refused | Program::Refuse(_) => true,
        Program::Ask(question, then, otherwise) => {
            !matches!(question, Question::Ruled(kind) | Question::RuledOnSlot(kind) if later(kind))
                && plain(then)
                && plain(otherwise)
        }
        Program::Tell(_, _, then) => plain(then),
        Program::Check(kind, _, then) | Program::CheckOnSlot(kind, _, then) => {
            !later(kind) && plain(then)
        }
        Program::Attempt(body, then, otherwise) => plain(body) && plain(then) && plain(otherwise),
        Program::Define(_, body, then) | Program::Put(_, body, then) => plain(body) && plain(then),
    }
}

#[test]
fn every_case_reads_and_prints_back_as_it_was() {
    let mut plain_cases = 0;
    let mut cases = 0;
    for (number, line) in CORPUS.lines().enumerate() {
        let case = Case::read(line).unwrap_or_else(|error| panic!("line {}: {error}", number + 1));
        assert_eq!(case.expression().to_string(), line, "line {}", number + 1);
        cases += 1;
        if case.rules.iter().all(|(_, program)| plain(program)) {
            plain_cases += 1;
        }
    }
    assert_eq!(cases, 4469);
    println!("{cases} cases, {plain_cases} plain");
}
