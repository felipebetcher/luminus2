//! An attempt opened in the order of the source: of the tasks inside it
//! that can step, the one at the earliest place steps first, and a space
//! inside it that may take its step at an earlier place takes it before.
//! While its earliest task waits on a fact made outside it, work outside
//! goes before any later task of it.
//! Every order ends alike, so it changes no verdict; it changes which
//! conflict the try meets first, which is what the log names.

#![feature(coroutines, coroutine_clone)]

use luminus_machine::{Ending, Failure, Machine};
use luminus_rules::{
    Acting, Action, Fact, Join, Kept, Met, Order, Question, Reason, Refusal, Rules, Runs, Value,
    ValueId, asked, attempt, attempt_in, final_value, owned, post, require, tells, waits,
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

#[waits]
fn refuses_with(question: RefusesWith, _: &Kept) -> Result<u32, Refusal> {
    Err(luminus_rules::refusal(u64::from(question.0)))
}

#[waits]
fn answers(_: &Kept) -> Result<u32, Refusal> {
    Ok(0)
}

#[waits]
fn refuses_after<'w>(question: RefusesAfter, world: &'w Kept) -> Result<u32, Refusal> {
    attempt(Acting::raw(), answers(world)).await?;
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
#[waits]
fn requires_two(question: Block, _: luminus_rules::Acting, _: &Kept) -> Result<u32, Refusal> {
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
                .answer(refuses_with)
                .answer(refuses_after)
                .block(requires_two);
            let world = Kept::new();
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

#[waits]
fn two_conflicts(_: &Kept) -> Result<u32, Refusal> {
    require(RefusesWith(1), &[], 0).await;
    require(RefusesWith(2), &[], 0).await;
    Ok(0)
}

#[waits]
fn tries<'w>(question: Tries, _: luminus_rules::Acting, world: &'w Kept) -> Result<u32, Refusal> {
    let order = match question.in_order {
        true => Order::Source,
        false => Order::Any,
    };
    let _ = attempt_in(Acting::raw(), order, two_conflicts(world)).await;
    Ok(0)
}

/// The refusals the log names of each run, over the engine's order and
/// 200 drawn ones.
fn logged(block: Tries) -> Vec<Vec<Refusal>> {
    let mut logged: Vec<Vec<Refusal>> = std::iter::once(None)
        .chain((1..=200).map(Some))
        .map(|seed| {
            let language = luminus_rules::Nothing.answer(refuses_with).block(tries);
            let world = Kept::new();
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

/// A world that says what an attempt in the order of the source met
/// (`Runs::failed`): the refusal, where it met one.
struct Saying(Kept);

impl Runs for Saying {
    type State = ();
    fn kept(&self) -> &Kept {
        &self.0
    }
    fn starting(&self) {}
    fn spent(&self, (): ()) -> Refusal {
        Refusal::Reason(Reason::Spent)
    }
    fn failed(&self, met: Met<'_>, _: &[luminus_rules::Asked]) -> Refusal {
        match met {
            Met::Refused(refusal) => refusal,
            _ => Refusal::Reason(Reason::Conflicted),
        }
    }
}

#[waits]
fn refuses_saying(question: RefusesWith, _: &Saying) -> Result<u32, Refusal> {
    Err(luminus_rules::refusal(u64::from(question.0)))
}

#[waits]
fn two_conflicts_saying(_: &Saying) -> Result<u32, Refusal> {
    require(RefusesWith(1), &[], 0).await;
    require(RefusesWith(2), &[], 0).await;
    Ok(0)
}

/// The block answers what its attempt was refused with: the number of a
/// refusal of the program, or 100 and the engine's reason.
#[waits]
fn says<'w>(question: Tries, _: luminus_rules::Acting, world: &'w Saying) -> Result<u32, Refusal> {
    let order = match question.in_order {
        true => Order::Source,
        false => Order::Any,
    };
    Ok(
        match attempt_in(Acting::raw(), order, two_conflicts_saying(world)).await {
            Ok(_) => 0,
            Err(Refusal::Data(id)) => u64::of(id) as u32,
            Err(Refusal::Reason(reason)) => 100 + reason as u32,
        },
    )
}

/// What the block answers in each run, over the engine's order and 200
/// drawn ones.
fn answered(block: Tries) -> Vec<Option<luminus_rules::Answer>> {
    let mut answered: Vec<_> = std::iter::once(None)
        .chain((1..=200).map(Some))
        .map(|seed| {
            let language = luminus_rules::NothingIn::<Saying>::new()
                .answer(refuses_saying)
                .block(says);
            let world = Saying(Kept::new());
            let mut machine = Machine::conduct(language, &world, &[asked(block)]);
            if let Some(seed) = seed {
                machine.draw_order(seed);
            }
            assert_eq!(
                machine.run_checking(10_000, Machine::audit),
                Ok(Ending::Done)
            );
            machine.verdict(asked(block))
        })
        .collect();
    answered.sort_by_key(|answer| format!("{answer:?}"));
    answered.dedup();
    answered
}

/// An attempt in the order of the source is refused with what it met
/// first, as its world says, the same in every order; an attempt in the
/// engine's order with the one fixed refusal, since what it meets first
/// follows the order.
#[test]
fn an_attempt_in_the_order_of_the_source_is_refused_with_what_it_met() {
    assert_eq!(answered(Tries { in_order: true }), [Some(Ok(1u32.id()))]);
    assert_eq!(
        answered(Tries { in_order: false }),
        [Some(Ok((100 + Reason::Conflicted as u32).id()))]
    );
}

/// Whether the first member of `Waits` has stood: told by its task once
/// its attempt has ended.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
struct Stood;

impl Value for Stood {
    fn id(self) -> ValueId {
        ().id()
    }
    fn of(_: ValueId) -> Stood {
        Stood
    }
}

impl Fact for Stood {
    type Holds = bool;
}

impl<W: ?Sized> Join<W> for Stood {
    fn join(self, old: bool, new: bool, _: &W) -> Option<bool> {
        (old == new).then_some(old)
    }
    fn is_final(self, _: bool, _: &W) -> bool {
        true
    }
    fn holds_a_hole(self, _: bool, _: &W) -> bool {
        false
    }
}

/// A block of two members, each an action its try posts: the second, in
/// an attempt in the order of the source, first reads what the first
/// tells.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Waits;

impl Value for Waits {
    fn id(self) -> ValueId {
        ().id()
    }
    fn of(_: ValueId) -> Waits {
        Waits
    }
}

impl Question for Waits {
    type Answer = u32;
    const BLOCK: bool = true;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
}

// Refuses with what it is asked once the first member has stood.
a_number!(RefusesOnceStood);

#[waits]
fn refuses_once_stood(question: RefusesOnceStood, _: &Kept) -> Result<u32, Refusal> {
    let _ = final_value(owned(Waits, Stood)).await;
    Err(luminus_rules::refusal(u64::from(question.0)))
}

/// A member of `Waits`, by its place.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Member(bool);

impl Value for Member {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Member {
        Member(bool::of(id))
    }
}

impl Action for Member {}

/// A member stands at its place: the first, then the second.
impl luminus_rules::OrderOfRuns<Kept> for Member {
    fn place(
        self,
        _: &[luminus_rules::ViewBinding],
        _: &Kept,
        _: &dyn Fn(luminus_rules::Cell) -> Option<ValueId>,
    ) -> Option<u64> {
        Some(u64::from(self.0))
    }
    fn order(
        _: (Self, &[luminus_rules::ViewBinding]),
        _: (Self, &[luminus_rules::ViewBinding]),
        _: &Kept,
        _: &dyn Fn(luminus_rules::Cell) -> Option<ValueId>,
    ) -> std::cmp::Ordering {
        std::cmp::Ordering::Equal
    }
}

#[waits]
fn member<'w>(member: Member, acting: Acting, world: &'w Kept) -> Result<(), Refusal> {
    match member.0 {
        false => first_member(acting, world).await,
        true => second_member(acting, world).await,
    }
}

#[waits]
fn first_member<'w>(acting: Acting, world: &'w Kept) -> Result<(), Refusal> {
    let _ = attempt(acting, answers(world)).await;
    tells::<Stood>().tell(Waits, Stood, true).await;
    Ok(())
}

#[waits]
fn refused_twice(_: &Kept) -> Result<u32, Refusal> {
    require(RefusesOnceStood(1), &[], 0).await;
    require(RefusesWith(2), &[], 0).await;
    Ok(0)
}

#[waits]
fn second_member<'w>(acting: Acting, world: &'w Kept) -> Result<(), Refusal> {
    let _ = attempt_in(acting, Order::Source, refused_twice(world)).await;
    Ok(())
}

#[waits]
fn waits<'w>(_: Waits, _: luminus_rules::Acting, _: &'w Kept) -> Result<u32, Refusal> {
    post(Member(false)).await;
    post(Member(true)).await;
    Ok(0)
}

/// The earliest task of an attempt in the order of the source waits on a
/// fact made outside it, which only work outside tells: no later task
/// steps until it is told, so the attempt logs the earlier conflict.
#[test]
fn a_task_after_one_that_waits_on_a_fact_made_outside_waits_for_it() {
    let mut logged: Vec<Vec<Refusal>> = std::iter::once(None)
        .chain((1..=200).map(Some))
        .map(|seed| {
            let language = luminus_rules::Nothing
                .answer(refuses_with)
                .answer(refuses_once_stood)
                .perform(member)
                .fact::<Stood>()
                .block(waits);
            let world = Kept::new();
            let mut machine = Machine::conduct(language, &world, &[asked(Waits)]);
            if let Some(seed) = seed {
                machine.draw_order(seed);
            }
            assert_eq!(
                machine.run_checking(10_000, Machine::audit),
                Ok(Ending::Done)
            );
            assert_eq!(machine.verdict(asked(Waits)), Some(Ok(0u32.id())));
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
    assert_eq!(logged, [vec![luminus_rules::refusal(1u64)]]);
}
