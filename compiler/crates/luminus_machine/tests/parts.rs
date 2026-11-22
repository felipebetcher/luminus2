//! A language over a part of the world, lifted into a larger world: its
//! rules, the join of its fact and whether the fact holds a hole are
//! given the part, and a rule over the whole world is listed after it.

#![feature(coroutines, coroutine_clone, coroutine_trait)]

use luminus_machine::{Ending, Machine};
use luminus_rules::{
    Fact, Join, NothingIn, Question, Reason, Refusal, Rules, Value, ValueId, ask, asked,
    final_value, owned, rule, tells,
};

/// The world the small language reads.
struct Part {
    base: u32,
    /// The one number its fact reads as a hole.
    hole: u32,
}

/// The world the whole language runs in, which holds the part.
struct Whole {
    part: Part,
    offset: u32,
}

impl AsRef<Part> for Whole {
    fn as_ref(&self) -> &Part {
        &self.part
    }
}

/// A number and the part's base.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Based(u32);

/// A block: the based number, kept as the fact `Kept`, and the whole's
/// offset.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Program(u32);

macro_rules! a_number {
    ($type:ident, $block:expr) => {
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
            const BLOCK: bool = $block;
            fn join(self, first: u32, second: u32) -> Option<u32> {
                (first == second).then_some(first)
            }
        }
    };
}
a_number!(Based, false);
a_number!(Program, true);

/// What a program kept: final once it is at least the part's base.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
struct Kept;

impl Value for Kept {
    fn id(self) -> ValueId {
        ().id()
    }
    fn of(_: ValueId) -> Kept {
        Kept
    }
}

impl Fact for Kept {
    type Holds = u32;
}

impl Join<Part> for Kept {
    fn join(self, old: u32, new: u32, _: &Part) -> Option<u32> {
        (old == new).then_some(new)
    }
    fn is_final(self, value: u32, world: &Part) -> bool {
        value >= world.base
    }
    fn holds_a_hole(self, value: u32, world: &Part) -> bool {
        value == world.hole
    }
}

#[rule]
fn based(question: Based, world: &Part) -> Result<u32, Refusal> {
    Ok(world.base + question.0)
}

#[rule]
fn program(question: Program, world: &Whole) -> Result<u32, Refusal> {
    let based = ask(Based(question.0)).await?;
    tells::<Kept>().tell(question, Kept, based).await;
    let kept: u32 = final_value(owned(question, Kept)).await;
    Ok(kept + world.offset)
}

#[test]
fn a_language_over_a_part_runs_in_the_whole() {
    let world = Whole {
        part: Part {
            base: 100,
            hole: 107,
        },
        offset: 1000,
    };
    let language = NothingIn::<Part>::new()
        .rule(based)
        .fact::<Kept>()
        .lifted::<Whole>()
        .block(program);
    let blocks = [asked(Program(2)), asked(Program(7))];
    let mut machine = Machine::conduct(language, &world, &blocks);
    assert_eq!(
        machine.run_checking(10_000, Machine::audit),
        Ok(Ending::Done)
    );
    assert_eq!(
        machine.verdict(blocks[0]),
        Some(Ok(1102u32.id())),
        "the part's rule and the whole's both read their world"
    );
    assert_eq!(
        machine.verdict(blocks[1]),
        Some(Err(Refusal::Reason(Reason::Conflicted))),
        "the part says the fact holds a hole, which a block's fact may not"
    );
}
