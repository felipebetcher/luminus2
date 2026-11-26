//! The ways the elaborator finds what nothing writes, in the language's
//! order (`language/syntax.md`, What is left out, Defaults): one list,
//! whose order is the order of the stages of the choices and the frames
//! that take them (`luminus_rules`, `Choice::STAGE`, `Fallback::STAGE`).
//! A stage is a variant's place in the list, so two kinds cannot take one
//! stage, and a way added between two moves the ones after it. No other
//! file of the crate writes a stage's number.
//!
//! Like Lean's `synthesizeSyntheticMVars`, which retries what waits in
//! one fixed chain of steps (`Elab/SyntheticMVars.lean`), and unlike its
//! default instances, whose order is a number on each declaration.

use luminus_rules::Stage;

/// A way of finding what nothing writes, in the language's order.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Way {
    /// A node whose types are not known but through itself is written as
    /// its form wrote it (`features/mod.rs`, `Meeting`): first, since what
    /// it tells is what unification would have told at once.
    Meeting,
    /// The search for tokens: the first of the language's ways of finding
    /// what the source leaves out (`features/tokens.rs`).
    Tokens,
    /// Decided holes: the third of the language's ways, after tokens and a
    /// type's one value, which is no choice of its own
    /// (`features/proofs/decided.rs`).
    Decided,
    /// The table of instances: the fourth of the language's ways of
    /// finding a binder a call leaves out (`features/table.rs`).
    Table,
    /// A fact in scope: the fifth (`features/tokens.rs`).
    Facts,
    /// A hypothesis: the sixth (`features/proofs/hypothesis.rs`).
    Hypothesis,
    /// What a branch taught: after every way of finding what is left out,
    /// before the defaults (`unify.rs`, `Taught`).
    Taught,
    /// A literal's type where nothing gives it: the first of the defaults.
    /// At the end of a definition a literal's hole is decided first, and
    /// `Natural` is its type only where nothing gave one
    /// (`language/values.md`; `features/roles.rs`, `LiteralType`).
    LiteralType,
    /// A value's own type where nothing tells it, a tuple's or a block's
    /// `Unit`: after a literal's type, before a binder's default
    /// (`features/roles.rs`, `OwnType`).
    OwnType,
    /// A binder's default: the last of the language's ways of finding a
    /// binder a call leaves out (`features/entries.rs`, `Defaulted`).
    Default,
    /// A goal no decider proved, refused where nothing decided its hole:
    /// after every other choice, the value a node's question says among
    /// them (`features/proofs/decided.rs`, `NotProved`).
    NotProved,
}

impl Way {
    /// The stage of the way: its place in the list, after propagation
    /// (`Stage::PROPAGATION`, 0).
    pub(crate) const fn stage(self) -> Stage {
        Stage(self as u32 + 1)
    }
}
