//! The answers of questions that evaluation and conversion read: the
//! layout of a type (`layout.rs`), a property of a type
//! (`features/properties`), and whether two mentions are one
//! (`features/levels.rs`). Each is a question of the engine, which a rule
//! answers by asking what it needs. A computation is a plain function and
//! asks nothing: it reads an answer only as a reply its rule received.
//!
//! **A computation runs inside a step of its rule** (`settled`), and
//! nowhere else: only this module makes a `Work`, so a rule cannot run a
//! computation and drop what it read. The work holds the rule's budget
//! and the replies it received (`Budget`), one value the rule hands from
//! step to step. A computation that reads a question the rule holds no
//! reply to notes it as wanted (`Work::want`) and goes on as if it waited
//! there: a step of evaluation stops in its value, which waits on the
//! question (`Head::Unanswered`, `evaluate.rs`), and a comparison stops
//! the way it was trying (`convert.rs`, `Residual`). A step gives nothing
//! back while a question is wanted, but where it reached a bound: the
//! first question wanted is asked, its reply added, and the step taken
//! again. A step may keep where it stands in its own state, as a
//! comparison does (`features/conversion.rs`, `Comparing`), and go on
//! from there; any other reads again what it read, from what evaluation
//! kept. So what a rule says, and what it asks, follow from its question
//! and the replies it received, and from nothing another rule did.
//!
//! **What is kept for every rule** (`evaluate.rs`, the store's memos) is
//! what a computation that wanted nothing gave, with the answers it read
//! (`Reads`). A reader that finds it kept reads those answers again from
//! its own replies: the first it holds no reply to is wanted, as a
//! computing reader would want it first, and what it reads waits on it.
//!
//! Time: one lookup for each answer read, and a step taken again for each
//! question a rule asks for its computations. Space: the replies of each
//! rule, and the answers each kept value read.

use luminus_rules::{Reason, Refusal, ask, rule};
use luminus_structures::{GrowingStack, Id, Map, Stacks, deeper};

use crate::World;
use crate::convert::Pair;
use crate::evaluate::Reader;
use crate::features::levels::IsOne;
use crate::features::properties::OfType;
use crate::layout::Laying;
use crate::values::{ReadUnder, Value};
use crate::world::{Asked, Wrong};

/// A question a computation reads the answer of.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Wanted {
    Layout(Laying),
    Property(OfType),
    /// Whether two mentions are one (`features/levels.rs`).
    One(Id<Pair>),
}

/// The answers a kept value read, in the order it read them, each once.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Reads(pub(crate) Option<Id<Box<[Wanted]>>>);

/// What a rule's computations spend and read: the steps they may take
/// before it refuses, and the replies the rule received.
#[derive(Clone, Debug)]
pub struct Budget {
    steps: u64,
    replies: Map<Wanted, u64>,
    /// Whether a computation reached a bound: taken again, it would reach
    /// it again.
    bounded: bool,
}

/// The steps a rule may take: a bound, past which it refuses.
const STEPS: u64 = 1 << 22;

/// The bytes the stacks of one computation may grow to: a bound, past
/// which it refuses.
const STACK: usize = 1 << 30;

impl Budget {
    pub fn new() -> Budget {
        Budget {
            steps: STEPS,
            replies: Map::default(),
            bounded: false,
        }
    }

    /// A computation that spends this budget, on a stack that grows.
    fn work(&mut self) -> Work<'_> {
        Work {
            budget: self,
            stack: GrowingStack::new(STACK, Stacks::default()),
            first: None,
            last: None,
            waited: 0,
            reads: Vec::new(),
        }
    }
}

impl Default for Budget {
    fn default() -> Self {
        Budget::new()
    }
}

/// One computation in work: the budget it spends and the replies it
/// reads, its stack, the questions it read with no reply, and the
/// answers it read.
pub struct Work<'a> {
    budget: &'a mut Budget,
    stack: GrowingStack,
    /// The question it read first with no reply: the one its step asks.
    first: Option<Wanted>,
    /// The question it read last with no reply.
    last: Option<Wanted>,
    /// How many times it read a question with no reply: a step that read
    /// one since a count was taken stopped there.
    waited: u64,
    reads: Vec<Wanted>,
}

impl Work<'_> {
    pub(crate) fn step(&mut self) -> Result<(), Wrong> {
        match self.budget.steps.checked_sub(1) {
            Some(steps) => {
                self.budget.steps = steps;
                Ok(())
            }
            None => {
                self.budget.bounded = true;
                Err(Wrong::Bound)
            }
        }
    }

    /// One level of a computation that nests, on a stack that grows:
    /// refused where the stack may grow no more.
    pub fn nested<T>(
        &mut self,
        level: impl FnOnce(&mut Self) -> Result<T, Wrong>,
    ) -> Result<T, Wrong> {
        match deeper(self, |work| &mut work.stack, level) {
            Some(result) => result,
            None => {
                self.budget.bounded = true;
                Err(Wrong::Bound)
            }
        }
    }

    /// Notes that the computation read `wanted` with no reply: it goes on
    /// as if what it read waits.
    fn want(&mut self, wanted: Wanted) {
        self.waited += 1;
        self.last = Some(wanted);
        self.first.get_or_insert(wanted);
    }

    /// How many times the computation read a question with no reply.
    pub(crate) fn waited(&self) -> u64 {
        self.waited
    }

    /// The question the computation read last with no reply.
    pub(crate) fn last_wanted(&self) -> Option<Wanted> {
        self.last
    }

    /// The question the computation read last with no reply, where it
    /// read one since `waited` counted `since`.
    pub(crate) fn stopped_since(&self, since: u64) -> Option<Wanted> {
        if self.waited == since {
            return None;
        }
        self.last
    }

    /// Where the answers read from here on start.
    pub(crate) fn read_mark(&self) -> usize {
        self.reads.len()
    }

    /// The answers read since `mark`, each once, in the order read.
    pub(crate) fn reads_since(&self, store: &crate::values::Store, mark: usize) -> Reads {
        let mut reads: Vec<Wanted> = Vec::new();
        for wanted in &self.reads[mark..] {
            if !reads.contains(wanted) {
                reads.push(*wanted);
            }
        }
        store.reads(reads)
    }
}

impl Reader<'_, '_> {
    /// The answer of `wanted`, as the rule received it; none, and the
    /// question wanted, where it holds no reply to it.
    pub(crate) fn answered(self, work: &mut Work<'_>, wanted: Wanted) -> Option<u64> {
        match work.budget.replies.get(&wanted) {
            Some(answer) => {
                work.reads.push(wanted);
                Some(*answer)
            }
            None => {
                work.want(wanted);
                None
            }
        }
    }

    /// Reads again the answers a kept value read: none where the rule
    /// holds a reply to each; the first it holds none to, wanted, where
    /// not.
    pub(crate) fn read_again(self, work: &mut Work<'_>, reads: Reads) -> Option<Wanted> {
        for wanted in self.store().reads_of(reads) {
            self.answered(work, *wanted)?;
        }
        None
    }
}

/// What `step` gives, a computation of a rule, on the rule's budget and
/// replies: where it read a question the rule holds no reply to, the
/// first such is asked, its reply added, and the step taken again. So
/// nothing it gives was decided while a question was wanted, but where
/// it reached a bound. A refusal of a property that names no term is
/// placed at `at`, where there is one.
#[rule]
pub(crate) fn settled<'b, T, Step>(
    at: Option<Asked>,
    budget: Budget,
    step: Step,
    world: &World<'b>,
) -> Result<(Budget, T), Refusal>
where
    Step: FnMut(&mut Work<'_>) -> T + Clone,
    T: Clone,
{
    let mut step = step;
    let mut budget = budget;
    loop {
        let (result, first) = {
            let mut work = budget.work();
            let result = step(&mut work);
            (result, work.first)
        };
        let wanted = match first {
            Some(wanted) if !budget.bounded => wanted,
            _ => return Ok((budget, result)),
        };
        drop(result);
        let answer = answer_of(at, wanted, world).await?;
        budget.replies.insert(wanted, answer);
    }
}

/// The weak head of a value where `read` reads it, as a step of the rule
/// (`settled`).
#[rule]
pub(crate) fn head_answered<'b>(
    at: Option<Asked>,
    budget: Budget,
    read: ReadUnder<Value>,
    world: &World<'b>,
) -> Result<(Budget, Result<Value, Wrong>), Refusal> {
    let reader = Reader::of(world, read);
    let value = read.subject;
    settled(
        at,
        budget,
        move |work: &mut Work<'_>| reader.weak_head(work, value),
        world,
    )
    .await
}

/// The answer of `wanted`, asked; a refusal of a property that names no
/// term is placed at `at`, where there is one.
#[rule]
pub(crate) fn answer_of<'b>(
    at: Option<Asked>,
    wanted: Wanted,
    world: &World<'b>,
) -> Result<u64, Refusal> {
    Ok(match wanted {
        // A type met again inside its own layout holds itself by
        // value: it has no size.
        Wanted::Layout(layout) => match ask(layout).await {
            Ok(laid) => luminus_rules::Value::id(laid).0,
            Err(Refusal::Reason(Reason::AsksItself)) => 0,
            Err(refusal) => return Err(refusal),
        },
        Wanted::One(pair) => u64::from(ask(IsOne(pair)).await?),
        Wanted::Property(property) => {
            let answer = ask(property).await;
            answer
                .map_err(|refusal| match at {
                    Some(at) => world.placed(at, refusal),
                    None => refusal,
                })?
                .0
        }
    })
}

/// What `read` gives, a computation whose result no rule reads: the
/// words of a fault, written once the rules ended. It holds no reply:
/// what waits on an answer is written as it stands.
pub(crate) fn for_words<T>(read: impl FnOnce(&mut Work<'_>) -> T) -> T {
    read(&mut Budget::new().work())
}
