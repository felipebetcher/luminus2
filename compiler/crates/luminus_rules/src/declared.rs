//! What a question and a fact declare.

use crate::values::Value;

/// How the rules that name a question answer it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Law {
    /// The most precise rule: it overrides the less precise ones.
    Override,
    /// Every rule, each answer joined to the others.
    Contribution,
}

/// When a question runs: the first stage propagates; a later one is a
/// choice, made where nothing else can move. Stages are ordered keys, so
/// a feature adds one without the engine changing.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Stage(pub u32);

impl Stage {
    pub const PROPAGATION: Stage = Stage(0);
}

/// A feature: what owns questions, kinds of piece and facts. A feature
/// gives rules only for its own questions, or for its own kinds of piece,
/// and tells only its own facts (README, "What is checked when a language
/// is built"): `Within` and `Tells` hold it to that when it is compiled.
pub trait Feature: 'static {}

/// What belongs to no feature: any feature may give it rules and tell it.
pub struct Unowned;

impl Feature for Unowned {}

/// A kind of piece, which a rule's pattern names.
pub trait Kind: 'static {
    type Owner: Feature = Unowned;
}

/// A question: a plain type, whose value is what is asked.
pub trait Question: Value {
    type Answer: Value;
    /// The feature it belongs to.
    type Owner: Feature = Unowned;
    /// How the rules that name it answer.
    const LAW: Law = Law::Override;
    /// What it is about: the kind a rule's pattern names, where it has one.
    fn subject(self) -> Option<std::any::TypeId> {
        None
    }
    fn stage(self) -> Stage {
        Stage::PROPAGATION
    }
    /// Two answers given to the question, joined; `None` refuses.
    fn join(self, first: Self::Answer, second: Self::Answer) -> Option<Self::Answer>;
    /// What every answer must pass, whichever rule gave it.
    fn admits(self, _: Self::Answer) -> bool {
        true
    }
    /// What it assumes of itself where answering it asks it again.
    fn assumption(self) -> Option<Self::Answer> {
        None
    }
    /// Whether it is a block's question, what the conductor asks of a
    /// block. Its one rule is the block's try (`Rules::block`), the one
    /// space where the block's facts are told, and only it names a
    /// block's fact (`owned`): so no tell of one can be written outside
    /// the try.
    const BLOCK: bool = false;
    /// Whether it restricts: every caller requires it (`require`), and a
    /// refusal of it is a conflict, which no rule sees. `ask` of it does
    /// not compile, so no rule can read as data the answer of a question
    /// written to restrict.
    const REQUIRED: bool = false;
    /// Where it is a block's question, the order of the block's try.
    fn order(self) -> crate::Order {
        crate::Order::Any
    }
}

/// A fact a block owns, by its form. Its order is by what the form is:
/// of facts of its kind read whole, a space freezes the least first. It
/// is read as it is told (`Join`) or whole (`Union`), as the language
/// lists it.
pub trait Fact: Value + Ord {
    type Holds: Value;
    /// The feature that tells it.
    type Owner: Feature = Unowned;
}

/// How a fact read as it is told joins, in a language whose rules share
/// `W`: its value may be a handle to what is interned in `W` by its
/// content, and its join reads it there. A fact whose join reads nothing
/// of the world joins in every language, as a rule that names no world
/// runs in every one.
pub trait Join<W: ?Sized>: Fact {
    /// The fact told `old`, then `new`; `None` refuses.
    fn join(self, old: Self::Holds, new: Self::Holds, world: &W) -> Option<Self::Holds>;
    fn is_final(self, value: Self::Holds, world: &W) -> bool;
    /// Whether `value` mentions a hole, read in the world, where a
    /// handle's content is: a block's fact may hold none.
    fn holds_a_hole(self, value: Self::Holds, world: &W) -> bool;
}

/// How a fact read whole joins, in a language whose rules share `W`: a
/// set many rules add to. A `Final` read of it waits until the space that
/// owns it has settled with no choice left, and gets what was told of it
/// there, or `empty` where nothing was; a write after that moves it is a
/// fault of the rules. Its union gives a value, so it never refuses: what
/// attempts inside a try told of it, held in their layers and joined as
/// each is kept, meets in any order with no conflict.
pub trait Union<W: ?Sized>: Fact {
    /// The value it starts from: the union's identity, so that a tell of
    /// it moves nothing.
    fn empty(self) -> Self::Holds;
    /// The fact told `old`, then `new`.
    fn union(self, old: Self::Holds, new: Self::Holds, world: &W) -> Self::Holds;
    /// Whether `value` mentions a hole, read in the world, where a
    /// handle's content is: a block's fact may hold none.
    fn holds_a_hole(self, value: Self::Holds, world: &W) -> bool;
}

/// What the engine reads of a question's declaration.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Declared {
    /// The kind of its subject (`Question::subject`).
    pub subject: Option<std::any::TypeId>,
    pub law: Law,
    pub stage: Stage,
    pub assumption: Option<crate::ValueId>,
}

/// What the store of holes reads of a value (Machine.v, `shape`): the
/// hole it is, or a rigid head, its arguments given apart.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    Refers(crate::values::Cell),
    Rigid(crate::ValueId),
}

/// How a language takes apart an equation of two values of holes, in a
/// language whose rules share `W` (Machine.v, "the holes"): a question of
/// two values, whose rule tells the equations of their parts and refuses
/// where two heads are apart. The engine binds a hole once in each layer
/// and never unifies: where a tell meets two values that are not one
/// value, it asks this question in a task of the teller's space, and a
/// refusal fails the attempt that space is in. A language that declares
/// none reads every value as a head of its own, so two values that are not
/// one conflict.
pub trait Equation<W: ?Sized>: Question {
    /// The question of `first = second`, two values told of `hole`: the
    /// hole names where the equation stands, for a fault to be placed.
    fn equating(
        hole: crate::values::Cell,
        first: crate::ValueId,
        second: crate::ValueId,
        world: &W,
    ) -> Self;
    /// The value that refers to `hole`, made in the world: a value that
    /// refers to a hole is that hole.
    fn hole(hole: crate::values::Cell, world: &W) -> crate::ValueId;
    /// What the store reads of `value`: the hole it refers to, or its head,
    /// with its arguments pushed onto `parts` in order.
    fn shape(value: crate::ValueId, world: &W, parts: &mut Vec<crate::ValueId>) -> Shape;
}
