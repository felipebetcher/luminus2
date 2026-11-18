//! A language written with `#[rule]`, run on the machine.

#![feature(coroutines, coroutine_clone, coroutine_trait)]

use machine::{Ending, Machine};
use rules::{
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
    let first = attempt(width(cell, 64)).await?;
    let second = attempt(width(cell, 32)).await;
    let held: u32 = final_value(rules::FactRef::Made(cell)).await;
    let bound = under(ScopeChange::Bind(7u32.id()), kind_of_first()).await?;
    assert_eq!(
        second,
        Err(Refusal::Reason(rules::Reason::Conflicted)),
        "a second filling conflicts, and the attempt is refused"
    );
    Ok(doubled * 1000 + first + held + bound)
}

#[test]
fn a_language_of_rules_answers_its_block() {
    let language = rules::Nothing.rule(base).rule(double).rule(block);
    let mut machine = Machine::conduct(language, &[asked(Block(4))]);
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
    let rule = block(Block(1));
    let _copy = clone_of(&rule);
}
