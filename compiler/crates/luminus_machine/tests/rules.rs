//! A language written with `#[rule]`, run on the machine.

#![feature(coroutines, coroutine_clone, coroutine_trait)]

use luminus_machine::{Ending, Machine};
use luminus_rules::{
    Cell, Question, Refusal, Rules, ScopeChange, Value, ValueId, ask, asked, attempt, fill,
    final_value, hole, rule, under, variable_type,
};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Base(u32);
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Double(u32);
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Block(u32);

macro_rules! a_value {
    ($type:ident) => {
        impl Value for $type {
            fn id(self) -> ValueId {
                ValueId(u64::from(self.0))
            }
            fn of(id: ValueId) -> Self {
                $type(id.0 as u32)
            }
        }
        impl Question for $type {
            type Answer = u32;
            fn join(self, first: u32, second: u32) -> Option<u32> {
                (first == second).then_some(first)
            }
        }
    };
}
a_value!(Base);
a_value!(Double);
a_value!(Block);

#[rule]
fn base(question: Base) -> Result<u32, Refusal> {
    Ok(question.0 + 1)
}

#[rule]
fn double(question: Double) -> Result<u32, Refusal> {
    let base = ask(Base(question.0)).await?;
    Ok(base * 2)
}

#[rule]
fn width(cell: Cell, value: u32) -> Result<u32, Refusal> {
    fill(cell, value).await;
    Ok(value)
}

#[rule]
fn kind_of_first() -> Result<u32, Refusal> {
    variable_type::<u32>(0).await
}

#[rule]
fn block(question: Block) -> Result<u32, Refusal> {
    let doubled = ask(Double(question.0)).await?;
    let cell = hole().await;
    // A hole made around an attempt is only asked inside it: the attempt
    // that tells the value it holds goes on, the one that tells another
    // conflicts.
    fill(cell, 64u32).await;
    let first = attempt(width(cell, 64, world)).await?;
    let second = attempt(width(cell, 32, world)).await;
    let held: u32 = final_value(luminus_rules::FactRef::Made(cell)).await;
    let bound = under(ScopeChange::Bind(7u32.id()), kind_of_first(world)).await?;
    assert_eq!(
        second,
        Err(Refusal::Reason(luminus_rules::Reason::Conflicted)),
        "a second filling conflicts, and the attempt is refused"
    );
    Ok(doubled * 1000 + first + held + bound)
}

#[test]
fn a_language_of_rules_answers_its_block() {
    let language = luminus_rules::Nothing.rule(base).rule(double).rule(block);
    let world = ();
    let mut machine = Machine::conduct(language, &world, &[asked(Block(4))]);
    assert_eq!(
        machine.run_checking(10_000, Machine::audit),
        Ok(Ending::Done)
    );
    assert_eq!(
        machine.verdict(asked(Block(4))),
        Some(Ok(ValueId(10_000 + 64 + 64 + 7)))
    );
}

#[test]
fn a_rule_is_cloned_while_it_waits() {
    fn clone_of<T: Clone>(rule: &T) -> T {
        rule.clone()
    }
    let world = ();
    let rule = block(Block(1), &world);
    let _copy = clone_of(&rule);
}

/// What a hole holds, once it holds it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Reads(Cell);

impl Value for Reads {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Self {
        Reads(Cell::of(id))
    }
}

impl Question for Reads {
    type Answer = u32;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
}

#[rule]
fn reads(question: Reads) -> Result<u32, Refusal> {
    Ok(final_value::<u32>(luminus_rules::FactRef::Made(question.0)).await)
}

/// Makes a hole, fills it, reads it, and refuses with the hole.
#[rule]
fn fill_and_refuse() -> Result<u32, Refusal> {
    let cell = hole().await;
    fill(cell, 5u32).await;
    ask(Reads(cell)).await?;
    Err(luminus_rules::refusal(cell))
}

#[rule]
fn asks_again_outside(question: Block) -> Result<u32, Refusal> {
    let Err(Refusal::Data(cell)) = attempt(fill_and_refuse(world)).await else {
        return Ok(question.0);
    };
    let twice = ask(Reads(Cell::of(cell))).await?;
    Ok(twice + 100)
}

/// A read made in an attempt that failed answers nothing outside it:
/// asked again there, the question waits on a hole no space made any
/// more, so the block waits for ever, with its answer kept or not.
#[test]
fn an_answer_read_through_a_failed_attempt_is_not_taken() {
    for remembers in [false, true] {
        let language = luminus_rules::Nothing.rule(reads).rule(asks_again_outside);
        let world = ();
        let mut machine = Machine::conduct(language, &world, &[asked(Block(1))]);
        machine.remembers(remembers);
        assert_eq!(
            machine.run_checking(10_000, Machine::audit),
            Ok(Ending::Done)
        );
        assert_eq!(
            machine.verdict(asked(Block(1))),
            None,
            "the block waits (answers kept: {remembers})"
        );
    }
}

#[rule]
fn asks_twice(question: Block) -> Result<u32, Refusal> {
    let first = ask(Double(question.0)).await?;
    let second = ask(Double(question.0)).await?;
    Ok(first + second)
}

/// A question asked twice where nothing it read changed is answered once.
#[test]
fn an_answer_is_taken_where_what_it_read_holds() {
    let language = luminus_rules::Nothing
        .rule(base)
        .rule(double)
        .rule(asks_twice);
    let world = ();
    let mut machine = Machine::conduct(language, &world, &[asked(Block(2))]);
    assert_eq!(
        machine.run_checking(10_000, Machine::audit),
        Ok(Ending::Done)
    );
    assert_eq!(machine.verdict(asked(Block(2))), Some(Ok(ValueId(12))));
    assert_eq!(
        machine.answers_taken(),
        1,
        "the second `Double` is taken, and with it its `Base`"
    );
}

/// One, once what a hole holds is 5: the requirement reads the hole.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct RequiresFive(Cell);

impl Value for RequiresFive {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Self {
        RequiresFive(Cell::of(id))
    }
}

impl Question for RequiresFive {
    type Answer = u32;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
}

#[rule]
fn requires_five(question: RequiresFive) -> Result<u32, Refusal> {
    luminus_rules::require(Reads(question.0), &[], 5).await;
    Ok(1)
}

/// Makes a hole, fills it, asks what requires it, and refuses with it.
#[rule]
fn fill_require_and_refuse() -> Result<u32, Refusal> {
    let cell = hole().await;
    fill(cell, 5u32).await;
    ask(RequiresFive(cell)).await?;
    Err(luminus_rules::refusal(cell))
}

#[rule]
fn requires_again_outside(question: Block) -> Result<u32, Refusal> {
    let Err(Refusal::Data(cell)) = attempt(fill_require_and_refuse(world)).await else {
        return Ok(question.0);
    };
    ask(RequiresFive(Cell::of(cell))).await
}

/// What a requirement read is part of what its asker's answer depends on:
/// outside the attempt that failed, the requirement waits on the hole, and
/// the block with it, with answers kept or not.
#[test]
fn an_answer_whose_requirement_read_through_a_failed_attempt_is_not_taken() {
    for remembers in [false, true] {
        let language = luminus_rules::Nothing
            .rule(reads)
            .rule(requires_five)
            .rule(requires_again_outside);
        let world = ();
        let mut machine = Machine::conduct(language, &world, &[asked(Block(3))]);
        machine.remembers(remembers);
        assert_eq!(
            machine.run_checking(10_000, Machine::audit),
            Ok(Ending::Done)
        );
        assert_eq!(
            machine.verdict(asked(Block(3))),
            None,
            "the block waits (answers kept: {remembers})"
        );
    }
}

#[rule]
fn fills_and_requires_twice(question: Block) -> Result<u32, Refusal> {
    let cell = hole().await;
    fill(cell, 5u32).await;
    let first = ask(RequiresFive(cell)).await?;
    let second = ask(RequiresFive(cell)).await?;
    Ok(question.0 + first + second)
}

/// A question whose requirement passed, asked again where what both read
/// holds, is answered once.
#[test]
fn an_answer_with_a_requirement_is_taken_where_it_holds() {
    let language = luminus_rules::Nothing
        .rule(reads)
        .rule(requires_five)
        .rule(fills_and_requires_twice);
    let world = ();
    let mut machine = Machine::conduct(language, &world, &[asked(Block(4))]);
    assert_eq!(
        machine.run_checking(10_000, Machine::audit),
        Ok(Ending::Done)
    );
    assert_eq!(machine.verdict(asked(Block(4))), Some(Ok(ValueId(6))));
    assert!(machine.answers_taken() >= 1, "the second ask is taken");
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Outer(u32);
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Inner(u32);
a_value!(Outer);
a_value!(Inner);

#[rule]
fn outer(question: Outer) -> Result<u32, Refusal> {
    ask(Inner(question.0)).await
}

/// One where nothing is in force; else, with nothing in force again, what
/// `Outer` answers, which asks this question again.
#[rule]
fn inner(question: Inner) -> Result<u32, Refusal> {
    if luminus_rules::in_force::<u32>(0).await.is_none() {
        return Ok(1);
    }
    match under(ScopeChange::Enforce(0, None), ask(Outer(question.0))).await {
        Ok(answer) => Ok(answer + 10),
        Err(_) => Ok(50),
    }
}

#[rule]
fn outer_then_inner(question: Block) -> Result<u32, Refusal> {
    ask(Outer(question.0)).await?;
    under(
        ScopeChange::Enforce(0, Some(ValueId(7))),
        ask(Inner(question.0)),
    )
    .await
}

/// An answer that entered a question not open where it was found is not
/// taken where that question is open: there the question asks itself.
#[test]
fn an_answer_is_not_taken_where_a_question_it_entered_is_open() {
    let verdicts: Vec<_> = [false, true]
        .into_iter()
        .map(|remembers| {
            let language = luminus_rules::Nothing
                .rule(outer)
                .rule(inner)
                .rule(outer_then_inner);
            let world = ();
            let mut machine = Machine::conduct(language, &world, &[asked(Block(3))]);
            machine.remembers(remembers);
            assert_eq!(
                machine.run_checking(10_000, Machine::audit),
                Ok(Ending::Done)
            );
            machine.verdict(asked(Block(3)))
        })
        .collect();
    assert_eq!(verdicts[0], Some(Ok(ValueId(50))));
    assert_eq!(verdicts[1], verdicts[0], "the answer kept or not");
}
