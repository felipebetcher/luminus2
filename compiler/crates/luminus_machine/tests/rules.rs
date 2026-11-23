//! A language written with `#[rule]`, run on the machine.

#![feature(coroutines, coroutine_clone)]

use luminus_machine::{Ending, Failure, Machine};
use luminus_rules::{
    Cell, Kept, Question, Refusal, Rules, ScopeChange, Stage, Value, ValueId, ask, asked, attempt,
    fill, final_value, hole, require, require_that, under, variable_type, waits,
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
                u64::from(self.0).id()
            }
            fn of(id: ValueId) -> Self {
                $type(u64::of(id) as u32)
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

#[waits]
fn base(question: Base, _: &Kept) -> Result<u32, Refusal> {
    Ok(question.0 + 1)
}

#[waits]
fn double(question: Double, _: &Kept) -> Result<u32, Refusal> {
    let base = ask(Base(question.0)).await?;
    Ok(base * 2)
}

#[waits]
fn width(cell: Cell, value: u32, _: &Kept) -> Result<u32, Refusal> {
    fill(cell, value).await;
    Ok(value)
}

#[waits]
fn kind_of_first(_: &Kept) -> Result<u32, Refusal> {
    variable_type::<u32>(0).await
}

#[waits]
fn block<'w>(question: Block, world: &'w Kept) -> Result<u32, Refusal> {
    let doubled = ask(Double(question.0)).await?;
    let cell = hole(()).await;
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
    let language = luminus_rules::Nothing
        .answer(base)
        .answer(double)
        .answer(block);
    let world = Kept::new();
    let mut machine = Machine::conduct(language, &world, &[asked(Block(4))]);
    assert_eq!(
        machine.run_checking(10_000, Machine::audit),
        Ok(Ending::Done)
    );
    assert_eq!(
        machine.verdict(asked(Block(4))),
        Some(Ok((10_000u64 + 64 + 64 + 7).id()))
    );
}

#[test]
fn a_rule_is_cloned_while_it_waits() {
    fn clone_of<T: Clone>(rule: &T) -> T {
        rule.clone()
    }
    let world = Kept::new();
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

#[waits]
fn reads(question: Reads, _: &Kept) -> Result<u32, Refusal> {
    Ok(final_value::<u32>(luminus_rules::FactRef::Made(question.0)).await)
}

/// Makes a hole, fills it, reads it, and refuses with the hole.
#[waits]
fn fill_and_refuse(_: &Kept) -> Result<u32, Refusal> {
    let cell = hole(()).await;
    fill(cell, 5u32).await;
    ask(Reads(cell)).await?;
    Err(luminus_rules::refusal(cell))
}

#[waits]
fn asks_again_outside<'w>(question: Block, world: &'w Kept) -> Result<u32, Refusal> {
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
        let language = luminus_rules::Nothing
            .answer(reads)
            .answer(asks_again_outside);
        let world = Kept::new();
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

#[waits]
fn asks_twice(question: Block, _: &Kept) -> Result<u32, Refusal> {
    let first = ask(Double(question.0)).await?;
    let second = ask(Double(question.0)).await?;
    Ok(first + second)
}

/// A question asked twice where nothing it read changed is answered once.
#[test]
fn an_answer_is_taken_where_what_it_read_holds() {
    let language = luminus_rules::Nothing
        .answer(base)
        .answer(double)
        .answer(asks_twice);
    let world = Kept::new();
    let mut machine = Machine::conduct(language, &world, &[asked(Block(2))]);
    assert_eq!(
        machine.run_checking(10_000, Machine::audit),
        Ok(Ending::Done)
    );
    assert_eq!(machine.verdict(asked(Block(2))), Some(Ok(12u64.id())));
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

#[waits]
fn requires_five(question: RequiresFive, _: &Kept) -> Result<u32, Refusal> {
    luminus_rules::require(Reads(question.0), &[], 5).await;
    Ok(1)
}

/// Makes a hole, fills it, asks what requires it, and refuses with it.
#[waits]
fn fill_require_and_refuse(_: &Kept) -> Result<u32, Refusal> {
    let cell = hole(()).await;
    fill(cell, 5u32).await;
    ask(RequiresFive(cell)).await?;
    Err(luminus_rules::refusal(cell))
}

#[waits]
fn requires_again_outside<'w>(question: Block, world: &'w Kept) -> Result<u32, Refusal> {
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
            .answer(reads)
            .answer(requires_five)
            .answer(requires_again_outside);
        let world = Kept::new();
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

#[waits]
fn fills_and_requires_twice(question: Block, _: &Kept) -> Result<u32, Refusal> {
    let cell = hole(()).await;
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
        .answer(reads)
        .answer(requires_five)
        .answer(fills_and_requires_twice);
    let world = Kept::new();
    let mut machine = Machine::conduct(language, &world, &[asked(Block(4))]);
    assert_eq!(
        machine.run_checking(10_000, Machine::audit),
        Ok(Ending::Done)
    );
    assert_eq!(machine.verdict(asked(Block(4))), Some(Ok(6u64.id())));
    assert!(machine.answers_taken() >= 1, "the second ask is taken");
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Outer(u32);
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Inner(u32);
a_value!(Outer);
a_value!(Inner);

#[waits]
fn outer(question: Outer, _: &Kept) -> Result<u32, Refusal> {
    ask(Inner(question.0)).await
}

/// One where nothing is in force; else, with nothing in force again, what
/// `Outer` answers, which asks this question again.
#[waits]
fn inner(question: Inner, _: &Kept) -> Result<u32, Refusal> {
    if luminus_rules::in_force::<u32>(0).await.is_none() {
        return Ok(1);
    }
    match under(ScopeChange::Enforce(0, None), ask(Outer(question.0))).await {
        Ok(answer) => Ok(answer + 10),
        Err(_) => Ok(50),
    }
}

#[waits]
fn outer_then_inner(question: Block, _: &Kept) -> Result<u32, Refusal> {
    ask(Outer(question.0)).await?;
    under(
        ScopeChange::Enforce(0, Some(7u64.id())),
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
                .answer(outer)
                .answer(inner)
                .answer(outer_then_inner);
            let world = Kept::new();
            let mut machine = Machine::conduct(language, &world, &[asked(Block(3))]);
            machine.remembers(remembers);
            assert_eq!(
                machine.run_checking(10_000, Machine::audit),
                Ok(Ending::Done)
            );
            machine.verdict(asked(Block(3)))
        })
        .collect();
    assert_eq!(verdicts[0], Some(Ok(50u64.id())));
    assert_eq!(verdicts[1], verdicts[0], "the answer kept or not");
}

/// Two holes, as one question.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Holes {
    h: Cell,
    g: Cell,
}

impl Value for Holes {
    fn id(self) -> ValueId {
        (self.g, self.h).id()
    }
    fn of(id: ValueId) -> Holes {
        let (g, h) = <(Cell, Cell)>::of(id);
        Holes { h, g }
    }
}

macro_rules! on_holes {
    ($type:ident) => {
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        struct $type(Holes);
        impl Value for $type {
            fn id(self) -> ValueId {
                self.0.id()
            }
            fn of(id: ValueId) -> Self {
                $type(Holes::of(id))
            }
        }
        impl Question for $type {
            type Answer = u32;
            fn join(self, first: u32, second: u32) -> Option<u32> {
                Some(first.max(second))
            }
        }
    };
}
on_holes!(Opens);
on_holes!(First);
on_holes!(Second);
on_holes!(Read);

/// A choice of the first later stage, on the two holes: a trial.
macro_rules! tried_on_holes {
    ($type:ident) => {
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        struct $type(Holes);
        impl Value for $type {
            fn id(self) -> ValueId {
                self.0.id()
            }
            fn of(id: ValueId) -> Self {
                $type(Holes::of(id))
            }
        }
        impl luminus_rules::Action for $type {
            fn stage(self) -> Stage {
                Stage(1)
            }
        }
    };
}
tried_on_holes!(FirstTry);
tried_on_holes!(SecondTry);

/// What `h` holds.
#[waits]
fn read(question: Read, _: &Kept) -> Result<u32, Refusal> {
    Ok(final_value::<u32>(luminus_rules::FactRef::Made(question.0.h)).await)
}

/// The frame of the trials: the holes, an attempt that waits on them, and
/// two choices, each a trial.
#[waits]
fn trials(_: Block, _: &Kept) -> Result<u32, Refusal> {
    let holes = Holes {
        h: hole(()).await,
        g: hole(()).await,
    };
    require(Opens(holes), &[], 0).await;
    luminus_rules::post(FirstTry(holes)).await;
    luminus_rules::post(SecondTry(holes)).await;
    Ok(0)
}

#[waits]
fn opens<'w>(question: Opens, world: &'w Kept) -> Result<u32, Refusal> {
    attempt(waits(question.0, world)).await
}

/// A space of its own, made before the trials, with a task waiting on
/// each hole.
#[waits]
fn waits(holes: Holes, _: &Kept) -> Result<u32, Refusal> {
    require(First(holes), &[], 0).await;
    require(Second(holes), &[], 0).await;
    Ok(0)
}

/// Once `h` holds, a hole made (the space written), and `Read` asked: it
/// must answer what `h` holds.
#[waits]
fn first(question: First, _: &Kept) -> Result<u32, Refusal> {
    let held = final_value::<u32>(luminus_rules::FactRef::Made(question.0.h)).await;
    hole(()).await;
    let read = ask(Read(question.0)).await?;
    if read == held {
        Ok(0)
    } else {
        Err(luminus_rules::refusal(read))
    }
}

/// Once `g` holds, the same.
#[waits]
fn second(question: Second, _: &Kept) -> Result<u32, Refusal> {
    final_value::<u32>(luminus_rules::FactRef::Made(question.0.g)).await;
    let held = final_value::<u32>(luminus_rules::FactRef::Made(question.0.h)).await;
    let read = ask(Read(question.0)).await?;
    if read == held {
        Ok(0)
    } else {
        Err(luminus_rules::refusal(read))
    }
}

#[waits]
fn tells_one_and_fails(holes: Holes, _: &Kept) -> Result<u32, Refusal> {
    fill(holes.h, 1u32).await;
    Err(luminus_rules::refusal(0u32))
}

/// A trial that fills `h` with 1, and fails.
#[waits]
fn first_try<'w>(question: FirstTry, world: &'w Kept) -> Result<(), Refusal> {
    let _ = attempt(tells_one_and_fails(question.0, world)).await;
    Ok(())
}

#[waits]
fn tells_two(holes: Holes, _: &Kept) -> Result<u32, Refusal> {
    fill(holes.g, 1u32).await;
    fill(holes.h, 2u32).await;
    Ok(0)
}

/// A trial that fills `g` with 1 and `h` with 2.
#[waits]
fn second_try<'w>(question: SecondTry, world: &'w Kept) -> Result<(), Refusal> {
    let _ = attempt(tells_two(question.0, world)).await;
    Ok(())
}

#[waits]
fn in_trials<'w>(question: Block, world: &'w Kept) -> Result<u32, Refusal> {
    attempt(trials(question, world)).await
}

/// A trial that fails gives its frame back as it was: an answer kept
/// inside it, read through a space it wrote, is not taken after, and a
/// requirement that passed in it, back from its copy, passes again.
#[test]
fn an_answer_read_in_a_failed_trial_is_not_taken_after() {
    let verdicts: Vec<_> = [false, true]
        .into_iter()
        .map(|remembers| {
            let language = luminus_rules::Nothing
                .answer(read)
                .answer(opens)
                .answer(first)
                .answer(second)
                .perform(first_try)
                .perform(second_try)
                .answer(in_trials);
            let world = Kept::new();
            let mut machine = Machine::conduct(language, &world, &[asked(Block(4))]);
            machine.remembers(remembers);
            assert_eq!(
                machine.run_checking(100_000, Machine::audit),
                Ok(Ending::Done)
            );
            (machine.verdict(asked(Block(4))), machine.answers_taken())
        })
        .collect();
    assert_eq!(verdicts[0].0, Some(Ok(0u64.id())));
    assert_eq!(verdicts[1].0, verdicts[0].0, "the answer kept or not");
}

/// Refuses with what it is asked.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct RefusesWith(u32);
a_value!(RefusesWith);

#[waits]
fn refuses_with(question: RefusesWith, _: &Kept) -> Result<u32, Refusal> {
    Err(luminus_rules::refusal(u64::from(question.0)))
}

#[waits]
fn requires_what_refuses(question: Block, _: &Kept) -> Result<u32, Refusal> {
    require(RefusesWith(question.0), &[], 1).await;
    Ok(question.0)
}

/// A requirement whose question refuses is a conflict: the block is
/// refused as by any conflict, and the log keeps the refusal its question
/// gave.
#[test]
fn a_requirement_refused_keeps_its_refusal() {
    let language = luminus_rules::Nothing
        .answer(refuses_with)
        .answer(requires_what_refuses);
    let world = Kept::new();
    let mut machine = Machine::conduct(language, &world, &[asked(Block(9))]);
    assert_eq!(
        machine.run_checking(10_000, Machine::audit),
        Ok(Ending::Done)
    );
    assert_eq!(
        machine.verdict(asked(Block(9))),
        Some(Err(Refusal::Reason(luminus_rules::Reason::Conflicted)))
    );
    let given: Vec<_> = machine
        .failures()
        .iter()
        .filter_map(|(_, failure)| match failure {
            luminus_machine::Failure::Unmet { given, .. } => Some(*given),
            _ => None,
        })
        .collect();
    assert_eq!(given, [Err(luminus_rules::refusal(9u64))]);
}

/// Asks what requires a refusal.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Between(u32);
a_value!(Between);

#[waits]
fn between(question: Between, _: &Kept) -> Result<u32, Refusal> {
    require(RefusesWith(question.0), &[], 1).await;
    Ok(question.0)
}

#[waits]
fn asks_between(question: Block, _: &Kept) -> Result<u32, Refusal> {
    ask(Between(question.0)).await
}

/// A conflict is logged with the questions open around what met it,
/// innermost first, out to its block's.
#[test]
fn a_conflict_is_logged_with_the_questions_it_was_met_under() {
    let language = luminus_rules::Nothing
        .answer(refuses_with)
        .answer(between)
        .answer(asks_between);
    let world = Kept::new();
    let mut machine = Machine::conduct(language, &world, &[asked(Block(9))]);
    assert_eq!(
        machine.run_checking(10_000, Machine::audit),
        Ok(Ending::Done)
    );
    let index = machine
        .failures()
        .iter()
        .position(|(_, failure)| matches!(failure, luminus_machine::Failure::Unmet { .. }))
        .expect("the requirement is logged");
    let under: Vec<_> = machine.failed_under(index).collect();
    assert_eq!(under, [asked(Between(9)), asked(Block(9))]);
}

/// Reads, in an attempt, what a hole holds once it holds it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct ReadsInAttempt(Cell);

impl Value for ReadsInAttempt {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Self {
        ReadsInAttempt(Cell::of(id))
    }
}

impl Question for ReadsInAttempt {
    type Answer = u32;
    const REQUIRED: bool = true;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
}

#[waits]
fn reads_in_attempt<'w>(question: ReadsInAttempt, world: &'w Kept) -> Result<u32, Refusal> {
    attempt(reads(Reads(question.0), world)).await
}

/// Requires, of a hole it fills only after, that an attempt reads 5 of
/// it, then 6 of another: the first requirement waits inside its attempt
/// and moves out, the second conflicts.
#[waits]
fn requires_before_filling(question: Block, _: &Kept) -> Result<u32, Refusal> {
    let [first, second] = [hole(()).await, hole(()).await];
    require(ReadsInAttempt(first), &[], 5).await;
    require(ReadsInAttempt(second), &[], 6).await;
    fill(first, 5u32).await;
    fill(second, question.0).await;
    Ok(question.0)
}

/// A requirement that waits moves out with the attempt it opened, and its
/// requirer goes on: where what it waits for is told, it passes or
/// conflicts as it would have in place, in any order.
#[test]
fn a_requirement_that_waits_moves_out_with_its_attempt() {
    for (filled, verdict) in [
        (6, Ok(6u64.id())),
        (7, Err(Refusal::Reason(luminus_rules::Reason::Conflicted))),
    ] {
        for seed in std::iter::once(None).chain((1..=50).map(Some)) {
            let language = luminus_rules::Nothing
                .answer(reads)
                .answer(reads_in_attempt)
                .answer(requires_before_filling);
            let world = Kept::new();
            let mut machine = Machine::conduct(language, &world, &[asked(Block(filled))]);
            if let Some(seed) = seed {
                machine.draw_order(seed);
            }
            assert_eq!(
                machine.run_checking(10_000, Machine::audit),
                Ok(Ending::Done)
            );
            assert_eq!(
                machine.verdict(asked(Block(filled))),
                Some(verdict),
                "filled with {filled}, order {seed:?}"
            );
        }
    }
}

/// That `cell` holds `expected`, read by asking `Reads`, which waits on
/// it in a frame above the body's; or, where `asks` is false, read in the
/// body itself.
#[waits]
fn holds_of(cell: Cell, expected: u32, asks: bool, _: &Kept) -> Result<(), Refusal> {
    let held = if asks {
        ask(Reads(cell)).await?
    } else {
        final_value::<u32>(luminus_rules::FactRef::Made(cell)).await
    };
    if held == expected {
        Ok(())
    } else {
        Err(luminus_rules::refusal(held))
    }
}

/// Requires of two holes it fills only after that they hold 5: each body
/// waits, the first in the frame of the question it asks, the second in
/// its own, and moves out. Then requires, of the first, a computation
/// that ends in place.
#[waits]
fn requires_computations<'w>(question: Block, world: &'w Kept) -> Result<u32, Refusal> {
    let [first, second] = [hole(()).await, hole(()).await];
    require_that(holds_of(first, 5, true, world)).await;
    require_that(holds_of(second, 5, false, world)).await;
    fill(first, 5u32).await;
    fill(second, question.0).await;
    require_that(holds_of(first, 5, false, world)).await;
    Ok(question.0)
}

/// A requirement of a computation that waits moves out with a copy of the
/// frame that holds it, and its requirer goes on: where what it waits for
/// is told, it passes or conflicts as it would have in place, in any
/// order, its answer kept or not; a conflict logs the refusal its body
/// gave.
#[test]
fn a_required_computation_that_waits_moves_out() {
    for (filled, verdict) in [
        (5, Ok(5u64.id())),
        (7, Err(Refusal::Reason(luminus_rules::Reason::Conflicted))),
    ] {
        for remembers in [false, true] {
            for seed in std::iter::once(None).chain((1..=50).map(Some)) {
                let language = luminus_rules::Nothing
                    .answer(reads)
                    .answer(requires_computations);
                let world = Kept::new();
                let mut machine = Machine::conduct(language, &world, &[asked(Block(filled))]);
                machine.remembers(remembers);
                if let Some(seed) = seed {
                    machine.draw_order(seed);
                }
                assert_eq!(
                    machine.run_checking(10_000, Machine::audit),
                    Ok(Ending::Done)
                );
                assert_eq!(
                    machine.verdict(asked(Block(filled))),
                    Some(verdict),
                    "filled with {filled}, order {seed:?}"
                );
                let refused: Vec<_> = machine
                    .failures()
                    .iter()
                    .filter_map(|(_, failure)| match failure {
                        luminus_machine::Failure::Required(refusal) => Some(*refusal),
                        _ => None,
                    })
                    .collect();
                let expected = if filled == 5 {
                    vec![]
                } else {
                    vec![luminus_rules::refusal(7u64)]
                };
                assert_eq!(refused, expected, "order {seed:?}");
            }
        }
    }
}

/// A put inside an attempt: the body of `under` starts where the engine
/// says it may run.
#[waits]
fn under_in_attempt<'w>(_: Block, world: &'w Kept) -> Result<u32, Refusal> {
    attempt(under_kind(world)).await
}

#[waits]
fn under_kind<'w>(world: &'w Kept) -> Result<u32, Refusal> {
    let bound = under(ScopeChange::Bind(7u32.id()), kind_of_first(world)).await?;
    Ok(bound + 1)
}

/// An attempt inside an attempt: the outer body goes on after the inner
/// one's answer.
#[waits]
fn attempt_in_attempt<'w>(_: Block, world: &'w Kept) -> Result<u32, Refusal> {
    attempt(attempts_once(world)).await
}

#[waits]
fn attempts_once<'w>(world: &'w Kept) -> Result<u32, Refusal> {
    let inner = attempt(width_free(world)).await?;
    Ok(inner + 1)
}

#[waits]
fn width_free(_: &Kept) -> Result<u32, Refusal> {
    Ok(20)
}

/// A put the engine refuses, inside an attempt: the body of the attempt
/// gets the refusal and goes on.
#[waits]
fn refused_put_in_attempt<'w>(_: Block, world: &'w Kept) -> Result<u32, Refusal> {
    attempt(refines_twice(world)).await
}

#[waits]
fn refines_twice<'w>(world: &'w Kept) -> Result<u32, Refusal> {
    under(ScopeChange::Bind(7u32.id()), refines_again(world)).await
}

#[waits]
fn refines_again<'w>(world: &'w Kept) -> Result<u32, Refusal> {
    under(ScopeChange::Refine(0, 3u32.id()), refined_twice(world)).await
}

#[waits]
fn refined_twice<'w>(world: &'w Kept) -> Result<u32, Refusal> {
    let again = under(ScopeChange::Refine(0, 4u32.id()), width_free(world)).await;
    Ok(match again {
        Err(Refusal::Reason(luminus_rules::Reason::AlreadyKnown)) => 30,
        _ => 0,
    })
}

/// The verdict of `Block(1)` in a language of the one rule given.
macro_rules! verdict_of {
    ($rule:expr) => {{
        let world = Kept::new();
        let language = luminus_rules::Nothing.answer($rule);
        let mut machine = Machine::conduct(language, &world, &[asked(Block(1))]);
        assert_eq!(
            machine.run_checking(10_000, Machine::audit),
            Ok(Ending::Done)
        );
        machine.verdict(asked(Block(1)))
    }};
}

#[test]
fn a_put_inside_an_attempt_runs_its_body() {
    assert_eq!(verdict_of!(under_in_attempt), Some(Ok(8u32.id())));
}

#[test]
fn an_attempt_inside_an_attempt_gives_its_answer_to_the_outer_body() {
    assert_eq!(verdict_of!(attempt_in_attempt), Some(Ok(21u32.id())));
}

#[test]
fn a_put_refused_inside_an_attempt_is_a_refusal_of_the_put() {
    assert_eq!(verdict_of!(refused_put_in_attempt), Some(Ok(30u32.id())));
}

/// A block whose try tells its one hole two values.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct TellsTwice;

impl Value for TellsTwice {
    fn id(self) -> ValueId {
        ().id()
    }
    fn of(_: ValueId) -> Self {
        TellsTwice
    }
}

impl Question for TellsTwice {
    type Answer = u32;
    const BLOCK: bool = true;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
}

#[waits]
fn tells_twice(_: TellsTwice, _: &Kept) -> Result<u32, Refusal> {
    let cell = hole(()).await;
    fill(cell, 2u32).await;
    fill(cell, 4u32).await;
    Ok(0)
}

#[test]
fn two_values_apart_name_the_hole_they_were_told_of() {
    let world = Kept::new();
    let language = luminus_rules::Nothing.block(tells_twice);
    let block = asked(TellsTwice);
    let mut machine = Machine::conduct(language, &world, &[block]);
    assert_eq!(
        machine.run_checking(10_000, Machine::audit),
        Ok(Ending::Done)
    );
    let unequal: Vec<_> = machine
        .failures()
        .iter()
        .filter_map(|(_, failure)| match *failure {
            Failure::Unequal {
                hole,
                first,
                second,
            } => Some((hole.is_hole(), first, second)),
            _ => None,
        })
        .collect();
    assert_eq!(
        unequal,
        [(true, 2u32.id(), 4u32.id())],
        "the conflict names the hole the block made"
    );
}

/// That a hole holds 5: an action, which fills it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct FillFive(Cell);

impl Value for FillFive {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Self {
        FillFive(Cell::of(id))
    }
}

impl luminus_rules::Action for FillFive {}

#[waits]
fn fill_five(action: FillFive, _: &Kept) -> Result<(), Refusal> {
    fill(action.0, 5u32).await;
    Ok(())
}

/// One, having posted that its hole holds 5.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Posts(Cell);

impl Value for Posts {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Self {
        Posts(Cell::of(id))
    }
}

impl Question for Posts {
    type Answer = u32;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
}

#[waits]
fn posts(question: Posts, _: &Kept) -> Result<u32, Refusal> {
    luminus_rules::post(FillFive(question.0)).await;
    Ok(1)
}

/// Asks `Posts` in an attempt that then fails, which drops the filling,
/// and again outside it: where the answer is taken from the memory, the
/// action it posted is posted again there.
#[waits]
fn posts_again<'w>(_: Block, world: &'w Kept) -> Result<u32, Refusal> {
    let cell = hole(()).await;
    let _ = attempt(asks_then_fails(cell, world)).await;
    let one = ask(Posts(cell)).await?;
    let held: u32 = final_value(luminus_rules::FactRef::Made(cell)).await;
    Ok(one + held)
}

#[waits]
fn asks_then_fails(cell: Cell, _: &Kept) -> Result<u32, Refusal> {
    ask(Posts(cell)).await?;
    Err(luminus_rules::refusal(0u32))
}

#[test]
fn an_answer_taken_again_posts_again_what_its_run_posted() {
    for remembers in [false, true] {
        let language = luminus_rules::Nothing
            .answer(posts)
            .perform(fill_five)
            .answer(posts_again);
        let world = Kept::new();
        let mut machine = Machine::conduct(language, &world, &[asked(Block(5))]);
        machine.remembers(remembers);
        assert_eq!(
            machine.run_checking(10_000, Machine::audit),
            Ok(Ending::Done)
        );
        assert_eq!(
            machine.verdict(asked(Block(5))),
            Some(Ok(6u32.id())),
            "the hole holds 5 outside the attempt (answers kept: {remembers})"
        );
        assert_eq!(
            machine.answers_taken(),
            u64::from(remembers),
            "the second `Posts` is taken from the memory where it keeps answers"
        );
    }
}

/// Posts `FillFive` twice in one space and once in an attempt inside it:
/// it runs once, as the one tell of the hole that is no equation shows.
#[waits]
fn posts_thrice<'w>(_: Block, world: &'w Kept) -> Result<u32, Refusal> {
    let cell = hole(()).await;
    luminus_rules::post(FillFive(cell)).await;
    luminus_rules::post(FillFive(cell)).await;
    attempt(posts_inside(cell, world)).await?;
    Ok(final_value(luminus_rules::FactRef::Made(cell)).await)
}

#[waits]
fn posts_inside(cell: Cell, _: &Kept) -> Result<u32, Refusal> {
    luminus_rules::post(FillFive(cell)).await;
    Ok(0)
}

#[test]
fn an_action_posted_here_or_around_runs_no_more() {
    let language = luminus_rules::Nothing
        .perform(fill_five)
        .answer(posts_thrice);
    let world = Kept::new();
    let mut machine = Machine::conduct(language, &world, &[asked(Block(6))]);
    assert_eq!(
        machine.run_checking(10_000, Machine::audit),
        Ok(Ending::Done)
    );
    assert_eq!(machine.verdict(asked(Block(6))), Some(Ok(5u32.id())));
    assert_eq!(
        machine.counts().rules_run,
        2,
        "the block's rule and one run of the action"
    );
}

/// Makes a hole described 9, reads its description, and refuses with the
/// hole and what it read.
#[waits]
fn describes_and_fails(_: &Kept) -> Result<u32, Refusal> {
    let cell = hole(9u32).await;
    let read: Option<u32> = luminus_rules::description(cell).await;
    Err(luminus_rules::refusal((cell, read.unwrap_or(0))))
}

/// A hole made with its description, and one made in an attempt that
/// fails: outside it, the first's description is read, and the second's
/// is gone with it.
#[waits]
fn descriptions<'w>(_: Block, world: &'w Kept) -> Result<u32, Refusal> {
    let outer = hole(7u32).await;
    let Err(Refusal::Data(failed)) = attempt::<u32, _>(describes_and_fails(world)).await else {
        return Ok(0);
    };
    let (inner, read_inside) = <(Cell, u32)>::of(failed);
    let outside: Option<u32> = luminus_rules::description(outer).await;
    let gone: Option<u32> = luminus_rules::description(inner).await;
    Ok(read_inside * 100 + outside.unwrap_or(0) * 10 + gone.map_or(0, |_| 1))
}

#[test]
fn a_description_lives_and_dies_with_its_hole() {
    let language = luminus_rules::Nothing.answer(descriptions);
    let world = Kept::new();
    let mut machine = Machine::conduct(language, &world, &[asked(Block(7))]);
    assert_eq!(
        machine.run_checking(10_000, Machine::audit),
        Ok(Ending::Done)
    );
    assert_eq!(machine.verdict(asked(Block(7))), Some(Ok(970u32.id())));
}

/// An action whose run requires what refuses.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct RequiresRefusal(u32);

impl Value for RequiresRefusal {
    fn id(self) -> ValueId {
        u64::from(self.0).id()
    }
    fn of(id: ValueId) -> Self {
        RequiresRefusal(u64::of(id) as u32)
    }
}

impl luminus_rules::Action for RequiresRefusal {}

#[waits]
fn requires_refusal(action: RequiresRefusal, _: &Kept) -> Result<(), Refusal> {
    require(RefusesWith(action.0), &[], 1).await;
    Ok(())
}

#[waits]
fn posts_what_requires(question: Block, _: &Kept) -> Result<u32, Refusal> {
    luminus_rules::post(RequiresRefusal(question.0)).await;
    Ok(question.0)
}

/// A conflict met in an action's run is logged under the action, as under
/// a question.
#[test]
fn a_conflict_is_logged_with_the_actions_it_was_met_under() {
    let language = luminus_rules::Nothing
        .answer(refuses_with)
        .perform(requires_refusal)
        .answer(posts_what_requires);
    let world = Kept::new();
    let mut machine = Machine::conduct(language, &world, &[asked(Block(9))]);
    assert_eq!(
        machine.run_checking(10_000, Machine::audit),
        Ok(Ending::Done)
    );
    let index = machine
        .failures()
        .iter()
        .position(|(_, failure)| matches!(failure, luminus_machine::Failure::Unmet { .. }))
        .expect("the requirement is logged");
    let under: Vec<_> = machine.failed_under(index).collect();
    assert_eq!(
        under,
        [
            asked(luminus_rules::Performed(RequiresRefusal(9))),
            asked(Block(9))
        ]
    );
}
