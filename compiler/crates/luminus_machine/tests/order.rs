//! An attempt opened in the order of the source: of the tasks inside it
//! that can step, the one at the earliest place steps first, and a space
//! inside it that may take its step at an earlier place takes it before.
//! Every order ends alike, so it changes no verdict; it changes which
//! conflict the try meets first, which is what the log names.

#![feature(coroutines, coroutine_clone, coroutine_trait)]

use luminus_machine::{Ending, Failure, Machine};
use luminus_rules::{
    Order, Question, Refusal, Rules, Value, ValueId, asked, attempt, attempt_in, require, rule,
};

macro_rules! a_number {
    ($type:ident) => {
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        struct $type(u32);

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
            const REQUIRED: bool = true;
            fn join(self, first: u32, second: u32) -> Option<u32> {
                (first == second).then_some(first)
            }
        }
    };
}

// Refuses with what it is asked.
a_number!(RefusesWith);
// Refuses with what it is asked once an attempt of its has ended, which
// it does by a step of its space.
a_number!(RefusesAfter);

#[rule]
fn refuses_with(question: RefusesWith) -> Result<u32, Refusal> {
    Err(luminus_rules::refusal(u64::from(question.0)))
}

#[rule]
fn answers() -> Result<u32, Refusal> {
    Ok(0)
}

#[rule]
fn refuses_after(question: RefusesAfter) -> Result<u32, Refusal> {
    attempt(answers(world)).await?;
    Err(luminus_rules::refusal(u64::from(question.0)))
}

/// A block whose try is opened in the order it names, and whose first
/// conflict waits for an attempt to end or not.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Block {
    in_order: bool,
    after: bool,
}

impl Value for Block {
    fn id(self) -> ValueId {
        (u64::from(self.in_order) | u64::from(self.after) << 1).id()
    }
    fn of(id: ValueId) -> Self {
        let word = u64::of(id);
        Block {
            in_order: word & 1 == 1,
            after: word & 2 == 2,
        }
    }
}

impl Question for Block {
    type Answer = u32;
    const BLOCK: bool = true;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
    fn order(self) -> Order {
        if self.in_order {
            Order::Source
        } else {
            Order::Any
        }
    }
}

/// Two requirements, each a conflict: the first written is at the
/// earlier place.
#[rule]
fn requires_two(question: Block) -> Result<u32, Refusal> {
    if question.after {
        require(RefusesAfter(1), &[], 0).await;
    } else {
        require(RefusesWith(1), &[], 0).await;
    }
    require(RefusesWith(2), &[], 0).await;
    Ok(0)
}

/// The refusals the conflicts of each run met first gave, over the
/// engine's order and 200 drawn ones.
fn met_first(block: Block) -> Vec<Refusal> {
    let mut met: Vec<Refusal> = std::iter::once(None)
        .chain((1..=200).map(Some))
        .map(|seed| {
            let language = luminus_rules::Nothing
                .rule(refuses_with)
                .rule(refuses_after)
                .block(requires_two);
            let world = ();
            let mut machine = Machine::conduct(language, &world, &[asked(block)]);
            if let Some(seed) = seed {
                machine.draw_order(seed);
            }
            assert_eq!(
                machine.run_checking(10_000, Machine::audit),
                Ok(Ending::Done)
            );
            assert_eq!(
                machine.verdict(asked(block)),
                Some(Err(Refusal::Reason(luminus_rules::Reason::Conflicted))),
                "every order ends alike"
            );
            let given: Vec<Refusal> = machine
                .failures()
                .iter()
                .filter_map(|(_, failure)| match failure {
                    Failure::Unmet {
                        given: Err(given), ..
                    } => Some(*given),
                    _ => None,
                })
                .collect();
            assert_eq!(given.len(), 1, "the try ends at its first conflict");

            given[0]
        })
        .collect();
    met.sort_by_key(|refusal| format!("{refusal:?}"));
    met.dedup();
    met
}

#[test]
fn the_engine_meets_either_conflict_first() {
    let block = Block {
        in_order: false,
        after: false,
    };
    assert_eq!(
        met_first(block),
        [luminus_rules::refusal(1u64), luminus_rules::refusal(2u64)]
    );
}

#[test]
fn a_try_in_the_order_of_the_source_meets_the_earliest_first() {
    let block = Block {
        in_order: true,
        after: false,
    };
    assert_eq!(met_first(block), [luminus_rules::refusal(1u64)]);
}

/// The first requirement's attempt ends by a step of its space, at a
/// place before the second requirement: in the order of the source it
/// ends, and the first conflicts, before the second is asked. In the
/// engine's own order a space steps only once no task can, so the second
/// may conflict first.
#[test]
fn a_try_in_the_order_of_the_source_takes_an_earlier_space_step_first() {
    let in_order = |in_order| Block {
        in_order,
        after: true,
    };
    assert!(met_first(in_order(false)).contains(&luminus_rules::refusal(2u64)));
    assert_eq!(met_first(in_order(true)), [luminus_rules::refusal(1u64)]);
}

/// A block whose try opens an attempt in the order it names, of two
/// conflicts, and stands whatever the attempt gives.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Tries {
    in_order: bool,
}

impl Value for Tries {
    fn id(self) -> ValueId {
        u64::from(self.in_order).id()
    }
    fn of(id: ValueId) -> Self {
        Tries {
            in_order: u64::of(id) == 1,
        }
    }
}

impl Question for Tries {
    type Answer = u32;
    const BLOCK: bool = true;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
}

#[rule]
fn two_conflicts() -> Result<u32, Refusal> {
    require(RefusesWith(1), &[], 0).await;
    require(RefusesWith(2), &[], 0).await;
    Ok(0)
}

#[rule]
fn tries(question: Tries) -> Result<u32, Refusal> {
    let order = match question.in_order {
        true => Order::Source,
        false => Order::Any,
    };
    let _ = attempt_in(order, two_conflicts(world)).await;
    Ok(0)
}

/// The refusals the log names of each run, over the engine's order and
/// 200 drawn ones.
fn logged(block: Tries) -> Vec<Vec<Refusal>> {
    let mut logged: Vec<Vec<Refusal>> = std::iter::once(None)
        .chain((1..=200).map(Some))
        .map(|seed| {
            let language = luminus_rules::Nothing.rule(refuses_with).block(tries);
            let world = ();
            let mut machine = Machine::conduct(language, &world, &[asked(block)]);
            if let Some(seed) = seed {
                machine.draw_order(seed);
            }
            assert_eq!(
                machine.run_checking(10_000, Machine::audit),
                Ok(Ending::Done)
            );
            assert_eq!(machine.verdict(asked(block)), Some(Ok(0u32.id())));
            machine
                .failures()
                .iter()
                .filter_map(|(_, failure)| match failure {
                    Failure::Unmet {
                        given: Err(given), ..
                    } => Some(*given),
                    _ => None,
                })
                .collect()
        })
        .collect();
    logged.sort_by_key(|refusals| format!("{refusals:?}"));
    logged.dedup();
    logged
}

/// An attempt in the order of the source logs the conflict that failed
/// it, the earliest, as a try does; an attempt in the engine's order
/// logs nothing, since which conflict it meets first follows the order.
#[test]
fn an_attempt_in_the_order_of_the_source_logs_its_first_conflict() {
    assert_eq!(
        logged(Tries { in_order: true }),
        [vec![luminus_rules::refusal(1u64)]]
    );
    assert_eq!(logged(Tries { in_order: false }), [Vec::<Refusal>::new()]);
}
