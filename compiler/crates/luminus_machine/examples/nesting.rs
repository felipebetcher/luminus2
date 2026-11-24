//! What a read costs under attempts nested deep: a block tells a fact in
//! its try, opens attempts `depth` deep, and reads the fact `reads` times
//! at the bottom. A read must cost what was told of its fact around it,
//! not the depth. With `asks`, the levels are questions asked with no
//! attempt between, each kept by the memory: what the bottom read must not
//! be copied into each level. `cargo run --release --example nesting --
//! DEPTH READS [asks]`.

#![feature(coroutines, coroutine_clone)]

use luminus_machine::{Ending, Machine};
use luminus_rules::{
    Acting, Fact, Join, Kept, Nothing, Question, Refusal, Rules, Value, ValueId, ask, asked,
    at_least, attempt, indices, owned, tells, waits,
};

/// The block: how deep it nests, and how many reads it makes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Block {
    depth: u32,
    reads: u32,
}

/// Whether the levels are asked with no attempt between.
static ASKS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

impl Value for Block {
    fn id(self) -> ValueId {
        (u64::from(self.depth) << 32 | u64::from(self.reads)).id()
    }
    fn of(id: ValueId) -> Block {
        let word = u64::of(id);
        Block {
            depth: (word >> 32) as u32,
            reads: word as u32,
        }
    }
}

impl Question for Block {
    type Answer = u32;
    const BLOCK: bool = true;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
}

/// The fact read: a number that only grows.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
struct Count;

impl Value for Count {
    fn id(self) -> ValueId {
        ().id()
    }
    fn of(_: ValueId) -> Count {
        Count
    }
}

impl Fact for Count {
    type Holds = u32;
}

impl<W: ?Sized> Join<W> for Count {
    fn join(self, old: u32, new: u32, _: &W) -> Option<u32> {
        Some(old.max(new))
    }
    fn is_final(self, _: u32, _: &W) -> bool {
        false
    }
    fn holds_a_hole(self, _: u32, _: &W) -> bool {
        false
    }
}

/// The attempts still to open under the block, with the reads at the
/// bottom.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Nest {
    block: Block,
    left: u32,
}

impl Value for Nest {
    fn id(self) -> ValueId {
        (u64::from(self.left) << 48
            | u64::from(self.block.depth) << 32
            | u64::from(self.block.reads))
        .id()
    }
    fn of(id: ValueId) -> Nest {
        let word = u64::of(id);
        Nest {
            block: Block {
                depth: (word >> 32 & 0xffff) as u32,
                reads: word as u32,
            },
            left: (word >> 48) as u32,
        }
    }
}

impl Question for Nest {
    type Answer = u32;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
}

#[waits]
fn nest<'w>(question: Nest, world: &'w Kept) -> Result<u32, Refusal> {
    if question.left == 0 {
        for _ in indices(0..question.block.reads) {
            at_least(owned(question.block, Count), 1u32).await;
        }
        return Ok(question.block.reads);
    }
    if ASKS.load(std::sync::atomic::Ordering::Relaxed) {
        return deeper(question, world).await;
    }
    attempt(Acting::raw(), deeper(question, world)).await
}

#[waits]
fn deeper(question: Nest, _: &Kept) -> Result<u32, Refusal> {
    ask(Nest {
        left: question.left - 1,
        ..question
    })
    .await
}

/// The block, in its try: it tells the fact, then nests.
#[waits]
fn block(block: Block, _: luminus_rules::Acting, _: &Kept) -> Result<u32, Refusal> {
    tells::<Count>().tell(block, Count, 1).await;
    ask(Nest {
        block,
        left: block.depth,
    })
    .await
}

fn main() {
    let mut arguments = std::env::args()
        .skip(1)
        .map(|word| word.parse::<u32>().expect("a depth and a number of reads"));
    let depth = arguments.next().unwrap_or(100);
    let reads = arguments.next().unwrap_or(10_000);
    let asks = std::env::args().nth(3).is_some_and(|word| word == "asks");
    ASKS.store(asks, std::sync::atomic::Ordering::Relaxed);
    let question = Block { depth, reads };
    let world = Kept::new();
    let language = Nothing.fact::<Count>().answer(nest).block(block);
    let mut machine = Machine::conduct(language, &world, &[asked(question)]);
    let start = std::time::Instant::now();
    assert_eq!(machine.run(u64::MAX), Ending::Done);
    assert_eq!(
        machine.verdict(asked(question)),
        Some(Ok(u64::from(reads).id()))
    );
    println!(
        "depth {depth}, reads {reads}: {} steps, {:.1} ms, {:.0} ns a read",
        machine.steps_taken(),
        start.elapsed().as_secs_f64() * 1e3,
        start.elapsed().as_secs_f64() * 1e9 / f64::from(reads),
    );
}
