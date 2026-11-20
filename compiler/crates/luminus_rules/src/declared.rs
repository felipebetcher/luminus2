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
}

/// A fact a block owns, by its form.
pub trait Fact: Value {
    type Holds: Value;
    /// The feature that tells it.
    type Owner: Feature = Unowned;
    /// The fact told `old`, then `new`; `None` refuses.
    fn join(self, old: Self::Holds, new: Self::Holds) -> Option<Self::Holds>;
    fn is_final(self, value: Self::Holds) -> bool;
    /// Whether it is read whole: a set many rules add to. A `Final` read
    /// of it that its value does not answer waits until the space that
    /// owns it has settled with no choice left, and gets what the space
    /// holds then; a write after that moves it is a fault of the rules.
    fn whole(self) -> bool {
        false
    }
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
