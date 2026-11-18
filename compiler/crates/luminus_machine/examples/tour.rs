//! A tour of the engine: a question and its rule, a rule that asks
//! another, a feature that owns what it adds, a block that keeps a fact,
//! the world the rules share, and the machine that runs them.
//! `cargo run --example tour`.

#![feature(coroutines, coroutine_clone, coroutine_trait)]

use luminus_machine::{Ending, Fact as Held, Machine};
use luminus_rules::{
    Fact, Feature, NothingIn, Question, Refusal, Rules, Value, ValueId, World, ask, asked, attempt,
    rule,
};

// ------------------------------------------------------------ values
// The engine holds every value as a `ValueId`: a value says how it is
// written as one and read back.

/// How much a number is when doubled.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Double(u32);

impl Value for Double {
    fn id(self) -> ValueId {
        ValueId(u64::from(self.0))
    }
    fn of(id: ValueId) -> Double {
        Double(id.0 as u32)
    }
}

/// A question: what it answers, and how two answers given to it join
/// (here two answers must agree).
impl Question for Double {
    type Answer = u32;
    type Owner = Doubling;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
}

/// The sum of two numbers, each doubled.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct SumOfDoubles(u32, u32);

impl Value for SumOfDoubles {
    fn id(self) -> ValueId {
        ValueId(u64::from(self.0) << 32 | u64::from(self.1))
    }
    fn of(id: ValueId) -> SumOfDoubles {
        SumOfDoubles((id.0 >> 32) as u32, id.0 as u32)
    }
}

impl Question for SumOfDoubles {
    type Answer = u32;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
}

// ------------------------------------------------------------ rules
// A rule is a function marked `#[rule]`: it takes its question and returns
// its answer. Each `.await` hands the engine one request and waits for
// the reply; the macro makes the function a coroutine, so a rule that
// waits keeps its place.

/// The simplest rule: answers at once. It also counts, in the world of
/// the language, how many times a number was doubled. A rule names the
/// world as a parameter where it reads it, and reaches it only inside
/// `with`, which cannot hold an `.await`; a rule that names none runs in
/// any world.
#[rule]
fn double(question: Double, world: &World<u32>) -> Result<u32, Refusal> {
    world.with(|doubled| *doubled += 1);
    Ok(2 * question.0)
}

/// A rule that asks: each `ask` is answered by whatever rule the language
/// has for that question, and an answer found once is kept by the memory.
#[rule]
fn sum_of_doubles(question: SumOfDoubles) -> Result<u32, Refusal> {
    let first = ask(Double(question.0)).await?;
    let second = ask(Double(question.1)).await?;
    Ok(first + second)
}

// ------------------------------------------------------------ a feature
// A feature owns questions, facts and kinds of subject, and adds rules
// only for what it owns: `Double` names `Doubling` as its owner, so only
// `Doubling` may give it a rule. Giving it one anywhere else does not
// compile.

struct Doubling;
impl Feature for Doubling {}

fn doubling<'w>(rules: impl Rules<'w, u32>) -> impl Rules<'w, u32> {
    rules.feature::<Doubling, _>(|doubling| doubling.rule(double))
}

// ------------------------------------------------------------ a fact
// A fact is what a block keeps: a value under a form, owned by the block
// that tells it. Its join says how a second tell meets the first, and
// `is_final` when nothing can change it any more.

/// The total a program computed.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Total;

impl Value for Total {
    fn id(self) -> ValueId {
        ValueId(0)
    }
    fn of(_: ValueId) -> Total {
        Total
    }
}

impl Fact for Total {
    type Holds = u32;
    fn join(self, old: u32, new: u32) -> Option<u32> {
        (old == new).then_some(new)
    }
    fn is_final(self, _: u32) -> bool {
        true
    }
}

// ------------------------------------------------------------ a block
// A block is a question the conductor asks. Its own facts are told in its
// try, the first attempt it opens: a conflict there refuses the block and
// leaves nothing behind. What the try told stays once the block answers.

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Program(u32, u32);

impl Value for Program {
    fn id(self) -> ValueId {
        SumOfDoubles(self.0, self.1).id()
    }
    fn of(id: ValueId) -> Program {
        let SumOfDoubles(a, b) = SumOfDoubles::of(id);
        Program(a, b)
    }
}

impl Question for Program {
    type Answer = u32;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
}

/// The block's try: computes the sum and keeps it as the fact `Total`.
#[rule]
fn computed(program: Program) -> Result<u32, Refusal> {
    let total = ask(SumOfDoubles(program.0, program.1)).await?;
    luminus_rules::tells::<Total>()
        .tell(program, Total, total)
        .await;
    Ok(total)
}

#[rule]
fn program(program: Program) -> Result<u32, Refusal> {
    attempt(computed(program, world)).await
}

// ------------------------------------------------------------ the machine

fn main() {
    // The world first: the language's rules hold it while they run.
    let world = World::new(0u32);

    // The language: a list of rules and facts built by type. Each rule
    // keeps its frames in a table of its own coroutine type; nothing is
    // boxed and nothing is looked up by name.
    let language = doubling(NothingIn::<u32>::new())
        .rule(sum_of_doubles)
        .fact::<Total>()
        .rule(program);

    // The conductor asks each block; the machine runs until nothing moves.
    let block = asked(Program(3, 4));
    let mut machine = Machine::conduct(language, &world, &[block]);
    let ending = machine.run(10_000);
    assert_eq!(ending, Ending::Done);

    // What the block answered, and what it kept.
    println!(
        "verdict: {:?}",
        machine.verdict(block).map(|answer| answer.map(u32::of))
    );
    for (fact, value) in machine.root_facts() {
        if let Held::Owned { kind, .. } = fact
            && kind == std::any::TypeId::of::<Total>()
        {
            println!("Total kept in Root: {}", u32::of(value));
        }
    }
    println!("steps: {}", machine.steps_taken());
    drop(machine);
    println!("numbers doubled: {}", world.into_inner());
}
