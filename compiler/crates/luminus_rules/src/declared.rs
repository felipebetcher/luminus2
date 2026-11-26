//! What a language declares of each kind of thing its rules name: a
//! question, an action and a choice with its place, a fact and its
//! lattice, and, once for its holes, the values they are told
//! (`Solution`) and what a maker says of a hole (`Description`).
//!
//! A language writes no order, no word and no lead. The engine orders
//! choices by stage, then place, then the order by structure
//! (`ContentOrder`, which `#[derive(ContentOrder)]` writes), and reads a
//! hole's class through its imitation (`head`).

use std::any::TypeId;

use luminus_structures::{ContentOrder, Identity};

use crate::datum::{Datum, Descriptions, Erased, Hole, Made, Place, Stage};

/// A feature: what owns questions, kinds of piece and facts. A feature
/// gives rules only for its own questions, or for its own kinds of piece,
/// and tells only its own facts: `Within` and `Tells` hold it to that when
/// it is compiled.
pub trait Feature: 'static {}

/// What belongs to no feature: any feature may give it rules and tell it.
pub struct Unowned;

impl Feature for Unowned {}

/// A kind of piece, which a rule's pattern names.
pub trait Kind: 'static {
    type Owner: Feature = Unowned;
}

/// A question: a plain type, whose value is what is asked, and whose
/// answer is a function of thresholds of what its rule reads.
pub trait Question: Datum {
    type Answer: Datum;
    /// The feature it belongs to.
    type Owner: Feature = Unowned;
    /// What it is about: the kind a rule's pattern names.
    fn subject(self) -> Option<TypeId> {
        None
    }
    /// Two answers given to it, in no order: where it runs in rounds, the
    /// answer joined with what it assumed. By default the two must be one
    /// datum, or one of them its assumption, which joined with any answer
    /// is the assumption: a round then settles at once at what its body
    /// found. A join that moves a round's answer up from what it assumed
    /// is written by the question. The net joins every pair both ways.
    fn join(self, one: Self::Answer, other: Self::Answer) -> Option<Self::Answer> {
        if one.identical(&other) {
            return Some(one);
        }
        let assumed = self.assumption()?;
        (one.identical(&assumed) || other.identical(&assumed)).then_some(assumed)
    }
    /// What it assumes of itself. A question that assumes something runs
    /// its rule in a round from its first ask, and an ask of it while
    /// answering it reads the assumption; the round's answer is its
    /// body's, joined with the assumption (`join`).
    fn assumption(self) -> Option<Self::Answer> {
        None
    }
    /// Whether it is a block's question, what the conductor asks of a
    /// block. Its one rule is the block's try (`Rules::block`), the one
    /// group where the block's facts are told, and only it names a block's
    /// fact (`owned`).
    const BLOCK: bool = false;
    /// Whether it restricts: every caller requires it (`require`), and a
    /// refusal of it is a conflict. `ask` of it does not compile.
    const REQUIRED: bool = false;
}

/// An action: an effect, posted (`post`) and run once in the group it is
/// posted in and in each group inside that posts it itself. It keeps no
/// answer; its refusal is a conflict. Its order by structure orders its
/// run among the others of its group.
pub trait Action: Datum + ContentOrder {
    type Owner: Feature = Unowned;
    /// What it is about: the kind a function's pattern names.
    fn subject(self) -> Option<TypeId> {
        None
    }
}

/// Where a run stands in the source: the place a fault, a stuck group and
/// a choice are reported at and taken in. A question or an action about a
/// node of the source is placed at it, and a run stands at the innermost
/// one it runs that is placed. Each question and action listed gives its
/// place, None where it is about no node: `#[derive(PlacedNowhere)]`
/// says that on the type, for every world. A run about a hole reads what
/// the hole's maker said (`described`), which never changes.
pub trait Placed<W: ?Sized>: Datum {
    fn place(self, world: &W, descriptions: Descriptions<'_>) -> Option<Place>;
}

/// An action of a later stage: taken at a barrier, the least first by
/// stage, then place, then the order by structure, in a trial the engine
/// opens. Its function is listed by `choose`.
pub trait Choice<W: ?Sized>: Action + Placed<W> + ContentOrder {
    /// Where it is taken among the kinds of choice: each kind has a stage
    /// of its own, which the listing checks when it is built.
    const STAGE: Stage;
    /// Kept only once no choice is left inside its trial.
    const HOLDS_TO_END: bool = false;
    /// The hole it is a way of finding. Where its trial is given up, the
    /// explanation keeps why, and a block left stuck on that hole is said
    /// with that cause (`Engine.v`, `choice_hole`).
    fn hole(self, world: &W) -> Option<Hole>;
}

/// A stage at which what a run has not found by then is taken as not
/// found (`known_by`): a kind the language lists (`Listing::fallback`)
/// with a stage no other kind holds, as a kind of choice is. It is never
/// posted: it names a stage, and the run that reads by it goes on itself.
pub trait Fallback: 'static {
    const STAGE: Stage;
}

/// A fact a block owns, by its form. How it is read is in its type
/// (`Read`): as it is told (`ReadAsTold`, its value a `Lattice`), or whole
/// (`ReadWhole`, its value a `Total`), which reads that nothing more is
/// told, so only what acts reads it (`whole_value`). Two facts of one
/// kind compare by structure, as two choices do: of two frozen that moved,
/// the fault names the least.
pub trait Fact: Datum + ContentOrder {
    type Holds: Datum;
    type Owner: Feature = Unowned;
    type Read: FactLaw = ReadAsTold;
}

/// How a fact is read: `ReadAsTold` or `ReadWhole`.
pub trait FactLaw: 'static {}

/// A fact read as it is told: a read of it waits for a final value or a
/// threshold.
pub struct ReadAsTold;

/// A fact read whole: read once the group that owns it has settled with no
/// choice left.
pub struct ReadWhole;

impl FactLaw for ReadAsTold {}
impl FactLaw for ReadWhole {}

/// How a value of a fact read as it is told joins, in a language whose
/// rules share `W`: in no order; `None` refuses. The join is commutative,
/// associative and idempotent, which the net checks on every pair it
/// meets, both ways.
pub trait Lattice<W: ?Sized>: Datum {
    fn join(self, other: Self, world: &W) -> Option<Self>;
    /// Whether nothing joins above it.
    fn is_final(self, world: &W) -> bool {
        let _ = world;
        true
    }
    /// The value with each value of the language's solution it holds
    /// given to `each` and replaced by what it gives: how a block that
    /// leaves reads its facts through its store. None by default.
    fn with_values(self, world: &W, each: &mut dyn FnMut(Erased) -> Erased) -> Self {
        let _ = (world, each);
        self
    }
}

/// How a value of a fact read whole joins: a union, which never refuses,
/// from its least value, the union's identity.
pub trait Total<W: ?Sized>: Datum {
    fn least() -> Self;
    fn union(self, other: Self, world: &W) -> Self;
    /// As `Lattice::with_values`.
    fn with_values(self, world: &W, each: &mut dyn FnMut(Erased) -> Erased) -> Self {
        let _ = (world, each);
        self
    }
}

/// A fact told one value: a second that is not the same datum refuses.
#[derive(Clone, Copy, Debug)]
pub struct Single<T>(pub T);

impl<T: Datum> luminus_structures::Identity for Single<T> {
    fn identical(&self, other: &Self) -> bool {
        self.0.identical(&other.0)
    }
    fn hash_identity<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.hash_identity(state);
    }
}

impl<T: Datum> Datum for Single<T> {
    type Parts = T::Parts;
    fn parts(self) -> T::Parts {
        self.0.parts()
    }
    fn from_parts(parts: T::Parts) -> Self {
        Single(T::from_parts(parts))
    }
}

impl<W: ?Sized, T: Datum> Lattice<W> for Single<T> {
    fn join(self, other: Self, _: &W) -> Option<Self> {
        self.0.identical(&other.0).then_some(self)
    }
    /// The value it holds, which may be the solution's.
    fn with_values(self, _: &W, each: &mut dyn FnMut(Erased) -> Erased) -> Self {
        Single(
            each(Erased::of(self.0))
                .read()
                .expect("a value given back as the kind it was given"),
        )
    }
}

/// A value a hole may be told, as the engine's holes read it.
pub trait Solution<W: ?Sized>: Datum + ContentOrder {
    /// What a head is, besides its parts: a constructor and its data.
    type Head: Datum + ContentOrder;
    /// What a maker says of a hole of these values.
    type Described: Description<W>;
    /// The value that is `hole`.
    fn hole(hole: Hole, world: &W) -> Self;
    /// What the holes read of `self`: a function of the value alone, which
    /// never reads through a hole. Its parts are pushed on `parts`, in
    /// order, where it is a head.
    fn shape(self, world: &W, parts: &mut Vec<Self>) -> Shape<Self::Head>;
    /// `head` over `parts`: the imitation of a hole.
    fn with_parts(head: Self::Head, parts: &[Self], world: &W) -> Self;
    /// What two values of `head` share: the head with what the language's
    /// equation reads beside the parts left out, such as a level. Two
    /// values of one key are taken apart part by part and compared by the
    /// equation; of two keys, the equation refuses them at once. A
    /// language whose heads hold nothing beside their parts keeps each
    /// head its own key.
    fn key(head: Self::Head, world: &W) -> Self::Head {
        let _ = world;
        head
    }
    /// The head of `hole`'s imitation at the key `key`: of that key, what
    /// the key leaves out `hole`'s own, so a read of a class's head never
    /// reads which of its values came first.
    fn own(hole: Hole, key: Self::Head, world: &W) -> Self::Head {
        let _ = hole;
        Self::key(key, world)
    }
    /// How deep a value goes: each of its parts lies below it. Every walk
    /// of the engine down a value ends on it; a value whose parts do not
    /// lie below it is the fault `Unmeasured`.
    fn depth(self, world: &W) -> u32;
    /// What the part `index` of the imitation of `of` at `head` is: its
    /// scope, its type and its place, as the language keeps them, read
    /// from what `of`'s maker said (`descriptions`). `before` are the
    /// parts of the imitation made before it, in order: a part under a
    /// binder of the head stands where that binder is of the type an
    /// earlier part is, which names it with no evaluation.
    fn part(
        of: Hole,
        head: Self::Head,
        index: u32,
        before: &[Hole],
        world: &W,
        descriptions: Descriptions<'_>,
    ) -> Self::Described;
    /// `self` written for a person, as the language writes it as far as
    /// its names allow: what a trace of a run shows of a value
    /// (`luminus_machine`, `trace.rs`). By default, as `Debug` writes it.
    fn write(self, world: &W, out: &mut String) {
        let _ = world;
        let _ = std::fmt::Write::write_fmt(out, format_args!("{self:?}"));
    }
}

/// What the holes read of a value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape<H> {
    /// The value is this hole.
    Hole(Hole),
    /// A head over parts, pushed in order, which the language's conversion
    /// takes apart: two values of one key (`Solution::key`) are one
    /// exactly where their parts are one and the equation holds of them;
    /// of two keys, never.
    Head(H),
    /// A head whose parts are made from the value where they are read,
    /// such as a number written in digits, the successor of the number
    /// one less: no hole is under it, and each of its parts is a leaf or a
    /// head of no part that the language keeps one value for, so two
    /// leaves are one exactly where their parts are the same values. Its
    /// parts are pushed as a head's are, and it is taken apart against a
    /// head of its key; no walk of the engine goes down them, which no
    /// cycle and no hole lie in.
    Leaf(H),
    /// A value the conversion does not take apart, such as a call that
    /// opens to a `match` stuck on a variable: only the language's
    /// equation compares it.
    Other,
    /// A value whose head waits on a hole: the language's equation
    /// compares it, and tells its hole its head once the value has one.
    Waits,
}

/// What a maker says a hole is: two makers in one block that say the same
/// make one hole. Its type says how the hole is made (`Made`): a `Hole`
/// any rule may tell, a `DecidedHole` its rule alone decides, or a `Name`
/// no rule tells.
pub trait Description<W: ?Sized>: Datum + ContentOrder {
    type Made: Made;
    /// Where the hole stands: a stuck group and a fault are reported there.
    fn place(self, world: &W) -> Option<Place>;
    /// What the maker said, written for a person: what a trace shows of a
    /// hole where it is made. By default, as `Debug` writes it.
    fn write(self, world: &W, out: &mut String) {
        let _ = world;
        let _ = std::fmt::Write::write_fmt(out, format_args!("{self:?}"));
    }
}

/// An action as the listing holds it: what is listed and posted, beside
/// questions, with no answer but that it holds.
#[derive(Clone, Copy, luminus_rule::Identity, luminus_rule::ContentOrder)]
pub struct Performed<A>(pub A);

/// Written as the action it performs.
impl<A: std::fmt::Debug> std::fmt::Debug for Performed<A> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(formatter)
    }
}

impl<A: Action> Datum for Performed<A> {
    type Parts = A::Parts;
    fn parts(self) -> A::Parts {
        self.0.parts()
    }
    fn from_parts(parts: A::Parts) -> Self {
        Performed(A::from_parts(parts))
    }
}
