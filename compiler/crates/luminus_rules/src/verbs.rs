//! What a rule hands the engine (`Verb`) and what it gets back (`Reply`):
//! the verbs of `Engine.v`'s `prog`, one for one. A rule is a coroutine
//! that yields verbs and is resumed with replies, so a rule that cannot go
//! on is kept where it stands.
//!
//! A rule writes no verb by hand: `requests.rs` builds each from typed
//! data, and the verbs that act hold an `Acting`, which only the engine's
//! listing makes. So a verb reaches the engine only as a request made it.

use std::any::TypeId;
use std::ops::Coroutine;

use luminus_structures::{Contents, Kept};

use crate::datum::{
    Answer, Datum, DecidedHole, Erased, Hole, Making, Refusal, ValueId, datum_of, word_of,
};

/// A coroutine of replies that answers `A`: a request of the engine, and a
/// guard as it runs. It is `Copy`: a trial copies its frame as bytes.
pub trait Request<A>:
    Coroutine<Reply, Yield = Verb, Return = Result<A, Refusal>> + Copy + Unpin
{
}
impl<A, C: Coroutine<Reply, Yield = Verb, Return = Result<A, Refusal>> + Copy + Unpin> Request<A>
    for C
{
}

/// A question or an action as the engine holds it: its type, and its
/// datum.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Posed {
    pub(crate) kind: TypeId,
    pub(crate) value: ValueId,
}

impl Posed {
    /// The question or action, where it is a `D`.
    #[must_use]
    pub fn read<D: Datum>(self) -> Option<D> {
        (self.kind == TypeId::of::<D>()).then(|| datum_of(self.value))
    }

    /// The action or the choice, where it is an `A` posted: what a
    /// conflict names of a choice whose run found no answer.
    #[must_use]
    pub fn action<A: crate::Action>(self) -> Option<A> {
        self.read::<crate::declared::Performed<A>>()
            .map(|performed| performed.0)
    }

    /// Its type.
    #[must_use]
    pub fn kind(self) -> TypeId {
        self.kind
    }

    /// Its datum, with no kind: what the engine keys it by.
    #[must_use]
    pub fn word(self) -> ValueId {
        self.value
    }
}

/// A question as the engine holds it.
pub fn posed<Q: crate::Question>(question: Q) -> Posed {
    posed_of(question)
}

pub(crate) fn posed_of<D: Datum>(datum: D) -> Posed {
    Posed {
        kind: TypeId::of::<D>(),
        value: word_of(datum),
    }
}

/// What a function acts with: the engine's listing makes one only for
/// the function of an action or a choice, for the language's equation,
/// and for the try of a block's question; the verbs that act hold it. A
/// question's function, given none, cannot act.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Acting(());

impl Acting {
    pub(crate) fn given() -> Acting {
        Acting(())
    }

    /// What a language of raw verbs acts with, as the machine's tests
    /// write the programs of `Engine.v`, where any task may act.
    #[cfg(feature = "raw")]
    pub fn raw() -> Acting {
        Acting(())
    }
}

/// A fact a block owns: its kind, the block (the question it was asked
/// as), and its form.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Owned {
    pub(crate) kind: TypeId,
    pub(crate) block: Posed,
    pub(crate) form: ValueId,
}

impl Owned {
    /// The fact's form, where it is a `F`.
    #[must_use]
    pub fn form<F: crate::Fact>(self) -> Option<F> {
        (self.kind == TypeId::of::<F>()).then(|| datum_of(self.form))
    }

    /// The block that owns it.
    #[must_use]
    pub fn block(self) -> Posed {
        self.block
    }

    /// Its kind: the type of its form.
    #[must_use]
    pub fn kind(self) -> TypeId {
        self.kind
    }
}

/// What a rule hands the engine: the verbs of `Engine.v`'s `prog`, with an
/// attempt a pair that brackets its body.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Verb {
    /// A question's answer (`Ask`); replied `Answer`.
    Ask(Posed),
    /// The answer a question must have (`Require`); replied `Done`.
    Require(Posed, ValueId),
    /// An action posted (`Post`); replied `Done`.
    Post(Posed),
    /// Goes on once the fact holds at least the value (`AtLeast`); replied
    /// `Done`.
    AtLeast(Owned, ValueId),
    /// The fact's value once it is final (`FinalValue`); replied `Value`.
    FinalValue(Owned),
    /// The value of a fact read whole, frozen at a barrier (`WholeValue`);
    /// replied `Value`.
    WholeValue(Acting, Owned),
    /// The hole's imitation, once its class holds a head; it waits in
    /// place until then (`HeadOf`). Replied `Datum`.
    Head(Hole),
    /// The first of two holes that holds a value, with it, once either
    /// does (the prototype of one order); replied `Either`.
    HeadOfEither(Hole, Hole),
    /// What the hole holds now, none where it is open; it never waits
    /// (the prototype of one order). Replied `Settled`.
    Told(Hole),
    /// The hole's imitation where its class holds a head, else its value
    /// (the prototype of one order: a reader that needs a weak head).
    Imitation(Hole),
    /// What its rule decided, once it has (`Bound`); replied `Datum`.
    Bound(DecidedHole),
    /// What the hole's maker said; it never changes. Replied `Datum`.
    Description(Hole),
    /// The imitation read through, at a barrier; none where nothing gives
    /// it one (`SettledValue`). Replied `Settled`.
    SettledValue(Acting, Hole),
    /// The hole a description names in the block (`MakeHole`,
    /// `MakeDecided`, by whether the description's type decides it; a
    /// name is a hole `MakeHole` makes that no rule tells); replied
    /// `Made`.
    MakeHole {
        acting: Acting,
        description: Erased,
        making: Making,
        order: DescriptionOrder,
    },
    /// The hole told a value (`Tell`); replied `Done`.
    Tell(Acting, Hole, ValueId),
    /// A block's fact told a value (`TellFact`); replied `Done`.
    TellFact(Owned, ValueId),
    /// A decided hole bound by its rule (`Decide`); replied `Done`.
    Decide(Acting, DecidedHole, ValueId),
    /// The items of a set of the world in the order by structure, which
    /// the engine compares with its order of holes (`in_order`); replied
    /// `Ordered`. A read of content, which waits on nothing and steps
    /// nothing: `Engine.v` has no verb for it.
    InOrder(InOrder),
    /// An attempt begins (`Attempt`): replied `Run` to the body, and later
    /// `Ended` to the run as it was when it opened.
    Open(Acting),
    /// The attempt's body has answered.
    Close(Answer),
}

/// What the engine hands a rule back.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Reply {
    /// The first resume.
    Start,
    /// A tell, a post or a requirement taken; a threshold reached.
    Done,
    /// What a question gave.
    Answer(Answer),
    /// A fact's value.
    Value(ValueId),
    /// A datum read back by the type its reader names: an imitation, a
    /// decision, a description.
    Datum(Erased),
    /// A settled value, or none.
    Settled(Option<Erased>),
    /// Of two holes read, the one read, and what it gave.
    Either(Hole, Erased),
    /// A hole made.
    Made(Hole),
    /// The items of a set, in order, as an array the engine made in the
    /// world's store: its word, read back only by `in_order`.
    Ordered(u64),
    /// A body may run.
    Run,
    /// What an attempt gave.
    Ended(Answer),
}

/// The order by structure of a kind of description, which the request that
/// makes a hole knows and the engine does not: the engine orders two holes
/// by what their makers said (`engine::compare_described`), two kinds by
/// where the language lists them (`Rules::description_rank`), never by a
/// name. Two are one where they are of one kind.
#[derive(Clone, Copy)]
pub struct DescriptionOrder {
    pub(crate) kind: TypeId,
    pub(crate) compare: fn(ValueId, ValueId, &Contents<'_>) -> std::cmp::Ordering,
}

impl DescriptionOrder {
    /// The order of descriptions of the kind `D`.
    pub(crate) fn of<D: Datum + luminus_structures::ContentOrder>() -> DescriptionOrder {
        DescriptionOrder {
            kind: TypeId::of::<D>(),
            compare: |one, other, contents| {
                datum_of::<D>(one).content_cmp(&datum_of::<D>(other), contents)
            },
        }
    }
}

impl PartialEq for DescriptionOrder {
    fn eq(&self, other: &Self) -> bool {
        self.kind == other.kind
    }
}

impl Eq for DescriptionOrder {}

impl std::hash::Hash for DescriptionOrder {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.kind.hash(state);
    }
}

impl std::fmt::Debug for DescriptionOrder {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("DescriptionOrder")
    }
}

/// A set of the world handed to the engine to be read in the order by
/// structure (`in_order`): its kind, its datum, and the function that
/// reads it of that kind, which only the request writes. Two are one
/// where they name one set.
#[derive(Clone, Copy)]
pub struct InOrder {
    pub(crate) kind: TypeId,
    pub(crate) set: ValueId,
    pub(crate) put: fn(&Kept, ValueId, &Contents<'_>) -> u64,
}

impl PartialEq for InOrder {
    fn eq(&self, other: &Self) -> bool {
        self.kind == other.kind && self.set == other.set
    }
}

impl Eq for InOrder {}

impl std::hash::Hash for InOrder {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.kind.hash(state);
        self.set.hash(state);
    }
}

impl std::fmt::Debug for InOrder {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("InOrder")
    }
}
