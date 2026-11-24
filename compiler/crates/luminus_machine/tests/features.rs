//! A feature that extends the language's questions: the choice of a rule
//! (`rules/DRules.v`, `rule_of`) by pattern, guard and law.

#![feature(coroutines, coroutine_clone)]

use std::any::TypeId;

use luminus_machine::{Ending, Machine};
use luminus_rules::{
    Fact, Feature, Join, Kept, Kind, Law, Question, Refusal, Rules, Uses, Value, ValueId, ask,
    asked, by_fact, by_question, tells, waits,
};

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
            Piece::Leaf(n) => (u64::from(n) << 1).id(),
            Piece::Pair(n) => (u64::from(n) << 1 | 1).id(),
        }
    }
    fn of(id: ValueId) -> Piece {
        let word = u64::of(id);
        let n = (word >> 1) as u32;
        if word & 1 == 0 {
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
#[waits]
fn any_size(_: Size, _: &Kept) -> Result<u32, Refusal> {
    Ok(1)
}
#[waits]
fn base_notes(_: Notes, _: &Kept) -> Result<u32, Refusal> {
    Ok(1)
}
fn base<'w>(rules: impl Rules<'w, Kept>) -> impl Rules<'w, Kept> {
    rules.answer(any_size).answer(base_notes)
}

// Pairs, a feature: a pair is of size 2 times its number, and notes bit 2.
#[waits]
fn pair_size(question: Size, _: &Kept) -> Result<u32, Refusal> {
    let Piece::Pair(n) = question.0 else {
        unreachable!("a rule for pairs is asked of pairs")
    };
    Ok(2 * n)
}
#[waits]
fn pair_notes(_: Notes, _: &Kept) -> Result<u32, Refusal> {
    Ok(2)
}
fn pairs<'w>(rules: impl Rules<'w, Kept>) -> impl Rules<'w, Kept> {
    rules.feature::<Pairs, _>(|pairs| {
        pairs
            .answer_for::<Pair, _, _, _>(pair_size)
            .contribute(pair_notes)
    })
}

// Even leaves: a guarded rule, above the base for leaves whose number is
// even; it notes bit 4. Its guard asks whether the piece is even.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Even(Piece);

impl Value for Even {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Even {
        Even(Piece::of(id))
    }
}

impl Question for Even {
    type Answer = bool;
    fn join(self, first: bool, second: bool) -> Option<bool> {
        (first == second).then_some(first)
    }
}

#[waits]
fn even(question: Even, _: &Kept) -> Result<bool, Refusal> {
    Ok(matches!(question.0, Piece::Leaf(n) if n % 2 == 0))
}
#[waits]
fn even_size(_: Size, _: &Kept) -> Result<u32, Refusal> {
    Ok(100)
}
#[waits]
fn even_notes(_: Notes, _: &Kept) -> Result<u32, Refusal> {
    Ok(4)
}
fn evens<'w>(rules: impl Rules<'w, Kept>) -> impl Rules<'w, Kept> {
    rules
        .answer(even)
        .guarded(
            by_question(|size: Size| (Even(size.0), Uses::NONE), |yes| yes),
            even_size,
        )
        .answer(even_notes)
}

fn answers<'w>(
    world: &'w Kept,
    language: impl Rules<'w, Kept>,
    question: impl Question,
) -> Option<Result<ValueId, Refusal>> {
    let block = asked(question);
    let mut machine = Machine::conduct(language, world, &[block]);
    assert_eq!(
        machine.run_checking(10_000, Machine::audit),
        Ok(Ending::Done)
    );
    machine.verdict(block)
}

#[test]
fn the_most_precise_rule_answers() {
    let world = Kept::new();
    let all = || evens(pairs(base(luminus_rules::Nothing)));
    assert_eq!(
        answers(&world, all(), Size(Piece::Pair(7))),
        Some(Ok(14u64.id())),
        "the rule for pairs is more precise than the base"
    );
    assert_eq!(
        answers(&world, all(), Size(Piece::Leaf(4))),
        Some(Ok(100u64.id())),
        "the guarded rule is above the base where its guard says yes"
    );
    assert_eq!(
        answers(&world, all(), Size(Piece::Leaf(3))),
        Some(Ok(1u64.id())),
        "where it says no, the base answers"
    );
}

#[test]
fn every_contribution_is_joined_in_any_order_of_the_features() {
    let a = answers(
        &Kept::new(),
        evens(pairs(base(luminus_rules::Nothing))),
        Notes(Piece::Leaf(1)),
    );
    let b = answers(
        &Kept::new(),
        base(pairs(evens(luminus_rules::Nothing))),
        Notes(Piece::Leaf(1)),
    );
    assert_eq!(a, Some(Ok(7u64.id())));
    assert_eq!(a, b);
}

#[test]
fn a_feature_that_names_no_rule_of_a_question_changes_nothing_of_it() {
    // `evens` names `Size` only for even leaves: pairs answer as without it.
    assert_eq!(
        answers(
            &Kept::new(),
            pairs(base(luminus_rules::Nothing)),
            Size(Piece::Pair(3))
        ),
        answers(
            &Kept::new(),
            evens(pairs(base(luminus_rules::Nothing))),
            Size(Piece::Pair(3))
        )
    );
}

// A guard by a fact: a block tells whether pieces are large, and a rule
// guarded by its final answer gives the size of every piece.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Run;

impl Value for Run {
    fn id(self) -> ValueId {
        ().id()
    }
    fn of(_: ValueId) -> Run {
        Run
    }
}

impl Question for Run {
    type Answer = u32;
    const BLOCK: bool = true;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
struct Large;

impl Value for Large {
    fn id(self) -> ValueId {
        ().id()
    }
    fn of(_: ValueId) -> Large {
        Large
    }
}

impl Fact for Large {
    type Holds = bool;
}

impl<W: ?Sized> Join<W> for Large {
    fn join(self, old: bool, new: bool, _: &W) -> Option<bool> {
        (old == new).then_some(new)
    }
    fn is_final(self, _: bool, _: &W) -> bool {
        true
    }
    fn holds_a_hole(self, _: bool, _: &W) -> bool {
        false
    }
}

#[waits]
fn large_size(_: Size, _: &Kept) -> Result<u32, Refusal> {
    Ok(1000)
}

// The block tells its own fact in its try, where its rule runs.
#[waits]
fn telling(large: bool, _: &Kept) -> Result<u32, Refusal> {
    tells::<Large>().tell(Run, Large, large).await;
    ask(Size(Piece::Leaf(3))).await
}
#[waits]
fn large_run<'w>(_: Run, _: luminus_rules::Acting, world: &'w Kept) -> Result<u32, Refusal> {
    telling(true, world).await
}
#[waits]
fn small_run<'w>(_: Run, _: luminus_rules::Acting, world: &'w Kept) -> Result<u32, Refusal> {
    telling(false, world).await
}

fn run_telling(large: bool) -> Option<Result<ValueId, Refusal>> {
    let guard = by_fact(|_: Size| (Run, Large), |large| large);
    let language = base(luminus_rules::Nothing)
        .fact::<Large>()
        .guarded(guard, large_size);
    if large {
        answers(&Kept::new(), language.block(large_run), Run)
    } else {
        answers(&Kept::new(), language.block(small_run), Run)
    }
}

#[test]
fn a_guard_by_a_fact_reads_its_final_answer() {
    assert_eq!(run_telling(true), Some(Ok(1000u64.id())));
    assert_eq!(run_telling(false), Some(Ok(1u64.id())));
}
