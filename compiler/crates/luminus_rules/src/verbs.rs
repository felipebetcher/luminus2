//! What a rule hands the engine (`Verb`) and what it gets back (`Reply`).
//! A rule is a coroutine that yields verbs and is resumed with replies,
//! so a rule that cannot go on is kept where it stands.

use std::any::TypeId;
use std::ops::Coroutine;

use crate::values::{Answer, CellKind, Refusal, ValueId};

/// A rule of answers of type `A`: the engine starts it, resumes it with
/// each reply, and it answers by returning.
///
/// A rule is `Copy`: a trial copies its frame as bytes. So everything a
/// rule keeps across a yield is `Copy`, and what grows is kept in the
/// language's `Kept`, by handle. A rule that keeps a `Vec` across a
/// yield is refused:
///
/// ```compile_fail,E0277
/// # #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// # use luminus_rules::*;
/// # #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// # struct Size;
/// # impl Value for Size { fn id(self) -> ValueId { ().id() } fn of(_: ValueId) -> Size { Size } }
/// # impl Question for Size {
/// #     type Answer = u32;
/// #     fn join(self, a: u32, b: u32) -> Option<u32> { (a == b).then_some(a) }
/// # }
/// #[rule]
/// fn sizes(question: Size) -> Result<u32, Refusal> {
///     let mut seen = Vec::new();
///     seen.push(ask(question).await?);
///     seen.push(ask(question).await?);
///     Ok(seen.iter().sum())
/// }
/// ```
pub trait Rule<A>:
    Coroutine<Reply, Yield = Verb, Return = Result<A, Refusal>> + Copy + Unpin
{
}
impl<A, C: Coroutine<Reply, Yield = Verb, Return = Result<A, Refusal>> + Copy + Unpin> Rule<A>
    for C
{
}

/// A question as the engine holds it: its type, and its value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Asked {
    pub question: TypeId,
    pub value: ValueId,
}

/// The asker's variables a question names, in order of first use: the
/// view its rule runs on.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Uses {
    levels: [u16; 7],
    length: u8,
}

impl Uses {
    pub const NONE: Uses = Uses {
        levels: [0; 7],
        length: 0,
    };

    pub fn of(levels: &[u32]) -> Uses {
        let mut uses = Uses::NONE;
        for &level in levels {
            uses.levels[uses.length as usize] = u16::try_from(level).expect("a level below 2^16");
            uses.length += 1;
        }
        uses
    }

    pub fn levels(&self) -> impl Iterator<Item = u32> + '_ {
        self.levels[..self.length as usize]
            .iter()
            .map(|level| u32::from(*level))
    }
}

/// A fact as the engine holds it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FactRef {
    /// A fact a block owns: its kind, the block (the question it was asked
    /// as), and its form.
    Owned {
        kind: TypeId,
        block: Asked,
        form: ValueId,
    },
    /// A hole's filling.
    Made(crate::Cell),
    /// A cell named by a value no step made: nothing tells it.
    Unmade(ValueId),
}

/// How a put changes what the body sees.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ScopeChange {
    /// A variable of a type.
    Bind(ValueId),
    /// A variable of a type, with its value.
    Define(ValueId, ValueId),
    /// What is known of a variable that nothing was known of.
    Refine(u32, ValueId),
    /// A context in force in a slot.
    Enforce(u32, Option<ValueId>),
}

/// What a rule asks.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Asking {
    /// Go on once the fact holds at least the value.
    AtLeast(FactRef, ValueId),
    /// The fact's final answer, once it has one.
    Final(FactRef),
    /// A question a rule answers, on the view of the variables it uses.
    Ruled(Asked, Uses),
    /// How many variables the rule sees.
    Depth,
    TypeAt(u32),
    /// The value of a variable, if it has one.
    ValueAt(u32),
    /// What is known of a variable, if anything.
    KnownAt(u32),
    /// The context in force in a slot, if any.
    InForce(u32),
    /// A hole, fresh at every ask, or a name, one for each question.
    NewCell(CellKind),
}

/// What a rule hands the engine: the five verbs of the design, with an
/// attempt, a put and a requirement of a computation each a pair that
/// brackets its body.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Verb {
    Ask(Asking),
    Tell(FactRef, ValueId),
    /// The answer a question must have.
    Require {
        question: Asked,
        uses: Uses,
        answer: ValueId,
    },
    /// A requirement of a computation begins: the body that follows, up to
    /// `Holds`, must not refuse. The engine replies `Done` to run it in
    /// place, or `Apart` where it runs on a task of its own.
    Requires,
    /// The body of a requirement of a computation has ended: a refusal is
    /// a conflict, which no rule sees.
    Holds(Result<(), Refusal>),
    /// A put begins; the engine replies `Run` or the put's refusal.
    Enter(ScopeChange),
    /// The put's body has answered.
    Leave,
    /// An attempt begins, its steps taken in this order; the engine
    /// replies `Run` to the body, and later `Ended` to the frame as it was
    /// when it opened.
    Open(Order),
    /// The attempt's body has answered.
    Close(Answer),
}

/// The order the steps inside an attempt are taken in. Every order ends
/// alike (`luminus_machine`), so it changes no answer; it changes which of
/// two conflicts is met first, which the engine logs.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Order {
    /// The engine's own.
    Any,
    /// The source's: of the tasks inside that can step, the one at the
    /// earliest place steps first, one step at a time.
    Source,
}

/// What the engine hands a rule back.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Reply {
    /// The first resume.
    Start,
    /// A tell or a requirement taken, a fact that holds at least a value.
    Done,
    /// What a question gave.
    Answer(Answer),
    /// A reading of something that may be absent.
    Read(Result<Option<ValueId>, Refusal>),
    /// A body may run.
    Run,
    /// What an attempt or a put gave.
    Ended(Answer),
    /// The body of a requirement of a computation goes on on a task of its
    /// own: its requirer goes on without it.
    Apart,
}
