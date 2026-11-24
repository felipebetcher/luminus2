//! A tour of the engine: a question and its waits, a rule that asks
//! another, a feature that owns what it adds, a block that keeps a fact,
//! the world the rules share, and the machine that runs them.
//! `cargo run --example tour`.

#![feature(coroutines, coroutine_clone)]

use luminus_machine::{Ending, Fact as Held, Machine};
use luminus_rules::{
    Arena, Fact, Feature, Join, Kept, NothingIn, Question, Refusal, Rules, Runs, Value, ValueId,
    ask, asked, waits,
};

// ------------------------------------------------------------ values
// The engine holds every value as a `ValueId`: a value says how it is
// written as one and read back.

/// How much a number is when doubled.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Double(u32);

impl Value for Double {
    fn id(self) -> ValueId {
        u64::from(self.0).id()
    }
    fn of(id: ValueId) -> Double {
        Double(u64::of(id) as u32)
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
        (u64::from(self.0) << 32 | u64::from(self.1)).id()
    }
    fn of(id: ValueId) -> SumOfDoubles {
        let word = u64::of(id);
        SumOfDoubles((word >> 32) as u32, word as u32)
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

/// The simplest rule: answers at once. It also notes, in what the rules
/// of the language share, each number it doubled. A rule names that
/// state as a parameter `world`, and is given it by `&`: all it can
/// change there is an `Arena`, which it pushes to and cannot read the
/// length of, so no rule sees what the others did. Nor does anyone after
/// the run: what was pushed follows the order of the steps and the trials
/// that failed, so only a handle a push gave reads it back. A rule is a
/// `#[waits]` function of its question and the world, and the engine runs
/// it as a run of its own, which keeps what it freezes in the world's
/// `Kept` where it waits (`Runs`).
#[waits]
fn double<'w>(question: Double, world: &'w Shared) -> Result<u32, Refusal> {
    world.doubled.push(question.0);
    Ok(2 * question.0)
}

/// What the rules of this language share.
#[derive(Default)]
struct Shared {
    doubled: Arena<u32>,
    kept: Kept,
}

impl Runs for Shared {
    type State = ();
    fn kept(&self) -> &Kept {
        &self.kept
    }
    fn starting(&self) {}
    fn spent(&self, (): ()) -> Refusal {
        Refusal::Reason(luminus_rules::Reason::Spent)
    }
}

/// A rule that asks: each `ask` is answered by whatever rule the language
/// has for that question, and an answer found once is kept by the memory.
#[waits]
fn sum_of_doubles(question: SumOfDoubles, _: &Shared) -> Result<u32, Refusal> {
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

fn doubling<'w>(rules: impl Rules<'w, Shared>) -> impl Rules<'w, Shared> {
    rules.feature::<Doubling, _>(|doubling| doubling.answer(double))
}

// ------------------------------------------------------------ a fact
// A fact is what a block keeps: a value under a form, owned by the block
// that tells it. Its join (`Join`) says how a second tell meets the
// first, and `is_final` when nothing can change it any more; both are
// given the world, where a value that is a handle finds its content.

/// The total a program computed.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
struct Total;

impl Value for Total {
    fn id(self) -> ValueId {
        ().id()
    }
    fn of(_: ValueId) -> Total {
        Total
    }
}

impl Fact for Total {
    type Holds = u32;
}

impl<W: ?Sized> Join<W> for Total {
    fn join(self, old: u32, new: u32, _: &W) -> Option<u32> {
        (old == new).then_some(new)
    }
    fn is_final(self, _: u32, _: &W) -> bool {
        true
    }
    fn holds_a_hole(self, _: u32, _: &W) -> bool {
        false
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
    const BLOCK: bool = true;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
}

/// The block's rule, which runs in its try, the one space where the
/// block's facts are told: computes the sum and keeps it as the fact
/// `Total`.
#[waits]
fn program(program: Program, _: luminus_rules::Acting, _: &Shared) -> Result<u32, Refusal> {
    let total = ask(SumOfDoubles(program.0, program.1)).await?;
    luminus_rules::tells::<Total>()
        .tell(program, Total, total)
        .await;
    Ok(total)
}

// ------------------------------------------------------------ the machine

fn main() {
    // What the rules share first: they hold it while they run.
    let world = Shared::default();

    // The language: a list of rules and facts built by type. Each rule
    // keeps its frames in a table of its own coroutine type; nothing is
    // boxed and nothing is looked up by name.
    let language = doubling(NothingIn::<Shared>::new())
        .answer(sum_of_doubles)
        .fact::<Total>()
        .block(program);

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
}
