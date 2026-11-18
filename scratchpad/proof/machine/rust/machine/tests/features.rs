//! A feature that extends the language's questions: the choice of a rule
//! (`rules/DRules.v`, `rule_of`) by pattern, guard and law.

#![feature(coroutines, coroutine_clone, coroutine_trait)]

use std::any::TypeId;

use machine::{Ending, Machine};
use rules::{Feature, Kind, Law, Question, Refusal, Rules, Value, ValueId, asked, rule};

/// A piece of one of two kinds, and its number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Piece {
    Leaf(u32),
    Pair(u32),
}

struct Leaf;
struct Pair;

/// The feature that adds pairs: it owns their kind.
struct Pairs;

impl Feature for Pairs {}
impl Kind for Leaf {}
impl Kind for Pair {
    type Owner = Pairs;
}

impl Value for Piece {
    fn id(self) -> ValueId {
        match self {
            Piece::Leaf(n) => ValueId(u64::from(n) << 1),
            Piece::Pair(n) => ValueId(u64::from(n) << 1 | 1),
        }
    }
    fn of(id: ValueId) -> Piece {
        let n = (id.0 >> 1) as u32;
        if id.0 & 1 == 0 {
            Piece::Leaf(n)
        } else {
            Piece::Pair(n)
        }
    }
}

/// How large a piece is: the most precise rule that names it answers.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Size(Piece);

impl Value for Size {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Size {
        Size(Piece::of(id))
    }
}

impl Question for Size {
    type Answer = u32;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
    fn subject(self) -> Option<TypeId> {
        Some(match self.0 {
            Piece::Leaf(_) => TypeId::of::<Leaf>(),
            Piece::Pair(_) => TypeId::of::<Pair>(),
        })
    }
}

/// What every feature notes of a piece: each contributes bits, joined.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Notes(Piece);

impl Value for Notes {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Notes {
        Notes(Piece::of(id))
    }
}

impl Question for Notes {
    type Answer = u32;
    const LAW: Law = Law::Contribution;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        Some(first | second)
    }
}

// The base: any piece is of size 1, and notes bit 1.
#[rule]
fn any_size(_: Size) -> Result<u32, Refusal> {
    Ok(1)
}
#[rule]
fn base_notes(_: Notes) -> Result<u32, Refusal> {
    Ok(1)
}
fn base(rules: impl Rules) -> impl Rules {
    rules.rule(any_size).rule(base_notes)
}

// Pairs, a feature: a pair is of size 2 times its number, and notes bit 2.
#[rule]
fn pair_size(question: Size) -> Result<u32, Refusal> {
    let Piece::Pair(n) = question.0 else {
        unreachable!("a rule for pairs is asked of pairs")
    };
    Ok(2 * n)
}
#[rule]
fn pair_notes(_: Notes) -> Result<u32, Refusal> {
    Ok(2)
}
fn pairs(rules: impl Rules) -> impl Rules {
    rules.feature::<Pairs, _>(|pairs| {
        pairs
            .rule_for::<Pair, _, _, _>(pair_size)
            .contribute(pair_notes)
    })
}

// Even leaves: a guarded rule, above the base for leaves whose number is
// even; it notes bit 4.
#[rule]
fn even(question: Size) -> Result<bool, Refusal> {
    Ok(matches!(question.0, Piece::Leaf(n) if n % 2 == 0))
}
#[rule]
fn even_size(_: Size) -> Result<u32, Refusal> {
    Ok(100)
}
#[rule]
fn even_notes(_: Notes) -> Result<u32, Refusal> {
    Ok(4)
}
fn evens(rules: impl Rules) -> impl Rules {
    rules.guarded(even, even_size).rule(even_notes)
}

fn answers(language: impl Rules, question: impl Question) -> Option<Result<ValueId, Refusal>> {
    let block = asked(question);
    let mut machine = Machine::conduct(language, &[block]);
    assert_eq!(
        machine.run_checking(10_000, Machine::audit),
        Ok(Ending::Done)
    );
    machine.verdict(block)
}

#[test]
fn the_most_precise_rule_answers() {
    let all = || evens(pairs(base(rules::Nothing)));
    assert_eq!(
        answers(all(), Size(Piece::Pair(7))),
        Some(Ok(ValueId(14))),
        "the rule for pairs is more precise than the base"
    );
    assert_eq!(
        answers(all(), Size(Piece::Leaf(4))),
        Some(Ok(ValueId(100))),
        "the guarded rule is above the base where its guard says yes"
    );
    assert_eq!(
        answers(all(), Size(Piece::Leaf(3))),
        Some(Ok(ValueId(1))),
        "where it says no, the base answers"
    );
}

#[test]
fn every_contribution_is_joined_in_any_order_of_the_features() {
    let a = answers(evens(pairs(base(rules::Nothing))), Notes(Piece::Leaf(1)));
    let b = answers(base(pairs(evens(rules::Nothing))), Notes(Piece::Leaf(1)));
    assert_eq!(a, Some(Ok(ValueId(7))));
    assert_eq!(a, b);
}

#[test]
fn a_feature_that_names_no_rule_of_a_question_changes_nothing_of_it() {
    // `evens` names `Size` only for even leaves: pairs answer as without it.
    assert_eq!(
        answers(pairs(base(rules::Nothing)), Size(Piece::Pair(3))),
        answers(evens(pairs(base(rules::Nothing))), Size(Piece::Pair(3)))
    );
}
