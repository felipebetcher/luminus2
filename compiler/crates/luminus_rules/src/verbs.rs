//! What a rule hands the engine (`Verb`) and what it gets back (`Reply`).
//! A rule is a coroutine that yields verbs and is resumed with replies,
//! so a rule that cannot go on is kept where it stands.

use std::any::TypeId;
use std::ops::Coroutine;

use crate::values::{Answer, Refusal, ValueId};

/// A coroutine of replies that answers `A`: what a guard is as it runs
/// (`listing.rs`, `Guard`), and a request of the engine (`requests.rs`).
/// It is `Copy`: a trial copies its frame as bytes.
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

/// What a function acts with: the engine makes one only for the function
/// of an action it performs (`Listing::perform`), and the verbs that act
/// hold it, so a question's function, given none, cannot act, and no verb
/// that acts is built by hand (`handed`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Acting(());

impl Acting {
    /// What the engine hands the function of an action, and the try a
    /// block's question opens.
    pub(crate) fn given() -> Acting {
        Acting(())
    }

    /// What a language of raw verbs acts with, as the machine's tests
    /// write rules as `Machine.v` does, where any task may act.
    #[cfg(feature = "raw")]
    pub fn raw() -> Acting {
        Acting(())
    }
}

/// What reads holes as they are (`as_they_are`), and acts as `Acting` does:
/// the engine makes one only for the function of an action whose type
/// declares that it reads an absence (`ReadsAbsence`), so no other
/// function can read one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Absence(Acting);

impl Absence {
    /// What the engine hands the function of an action that reads an
    /// absence.
    pub(crate) fn given() -> Absence {
        Absence(Acting(()))
    }

    /// What acts, beside the read.
    pub fn acting(self) -> Acting {
        self.0
    }
}

/// A fact a block owns: its kind, the block (the question it was asked
/// as), and its form.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Owned {
    pub kind: TypeId,
    pub block: Asked,
    pub form: ValueId,
}

/// A fact a tell names: a block's, or a cell named by a value no step
/// made, which nothing tells. A hole is filled (`Verb::Fill`), with what
/// acts.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Told {
    Owned(Owned),
    Unmade(ValueId),
}

impl Told {
    /// The fact as it is read.
    pub fn fact(self) -> FactRef {
        match self {
            Told::Owned(owned) => FactRef::Owned(owned),
            Told::Unmade(value) => FactRef::Unmade(value),
        }
    }
}

/// A fact as the engine holds it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FactRef {
    /// A fact a block owns.
    Owned(Owned),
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
    /// The hole its description names in the block (Machine.v `Makes`):
    /// every maker in the block that says the same of a hole makes that
    /// hole, and the space that asks makes it too.
    NewHole(Acting, ValueId),
    /// A hole named by where it is made (Machine.v `NewCell Hole`,
    /// `hole_of`), fresh at every place, with what its maker says of it.
    /// No language makes one; the search's programs do, as Machine.v runs
    /// them.
    NewHoleHere(Acting, ValueId),
    /// A name, one for each question.
    NewName,
    /// What the maker of a hole said it is: read off the hole's name, so
    /// it is the same wherever and whenever it is read.
    Description(crate::Cell),
    /// Go on once any hole watched since the last such ask has a head
    /// (`Verb::Watch`); it says none.
    AnyFilled,
    /// The value a hole is settled at: at a barrier with no choice left,
    /// the least, by the language's order (`Equation::order`), of the
    /// values its equations take as one; at a barrier with no freeze left
    /// either, none where it leads to no value. It reads an absence, so it
    /// takes what acts.
    Settled(Acting, crate::Hole),
    /// A hole as it is: the value it leads to now, or none where it is
    /// open. It steps at once and reads an absence where no barrier is, so
    /// only an action may make it, and only to tell what every later
    /// filling keeps: a hole filled after meets what it told as an
    /// equation (Machine.v `AsItIs`).
    AsItIs(Acting, crate::Hole),
    /// The holes watched since the last such ask (`Verb::Watch`), as they
    /// are at one instant: a word whose bit `i` says the `i`th of them, of
    /// 64 at most, leads to a value now. It is `AsItIs` of each, read in
    /// one step, so no other task steps between two of the reads.
    AsTheyAre(Acting),
    /// Every value of a hole's class, past and future (Machine.v `Each`):
    /// once the class holds one, the run is kept as it is, and taken up
    /// again, as a run of its own, at each value the class holds and at
    /// each that joins it after, replied `Read(Some(value))`; the run
    /// that asked is replied `Read(None)` and goes on. It acts: each run
    /// taken up is posted, as an action is.
    EveryValue(Acting, crate::Hole),
    /// What a hole its maker decides is bound to by its rule (Machine.v
    /// `Decides`), once it is: the value its rule decided, the same in
    /// every order, where its class may hold others. A read of a hole its
    /// maker does not decide is the fault of the rules.
    Bound(crate::Hole),
}

/// What a rule hands the engine: the five verbs of the design, with an
/// attempt and a put each a pair that brackets its body.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Verb {
    Ask(Asking),
    /// A fact told.
    Tell(Told, ValueId),
    /// A hole filled.
    Fill(Acting, crate::Cell, ValueId),
    /// A hole its maker decides bound by its rule (Machine.v `Decides`):
    /// the one binding a tell never moves.
    Decide(Acting, crate::Cell, ValueId),
    /// The answer a question must have.
    Require {
        question: Asked,
        uses: Uses,
        answer: ValueId,
    },
    /// An action posted, on the view of the variables `uses` names.
    Post {
        action: Asked,
        uses: Uses,
    },
    /// A hole the next `Asking::AnyFilled` waits on, or the next
    /// `Asking::AsTheyAre` reads.
    Watch(crate::Hole),
    /// A put begins; the engine replies `Run` or the put's refusal.
    Enter(ScopeChange),
    /// The put's body has answered.
    Leave,
    /// An attempt begins, its steps taken in this order; the engine
    /// replies `Run` to the body, and later `Ended` to the frame as it was
    /// when it opened.
    Open(Acting, Order),
    /// The attempt's body has answered.
    Close(Answer),
    /// A run taken up at a value of a hole's class has answered
    /// (`Asking::EveryValue`): it ends, and a refusal is a conflict.
    TakenUp(Answer),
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
}
