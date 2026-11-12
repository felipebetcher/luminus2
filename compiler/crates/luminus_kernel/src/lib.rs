//! The rules of the language, once, and the check of a finished definition.

mod action;
mod admit;
mod arithmetic;
mod cast;
mod check;
mod class;
mod collect;
mod computation;
mod convert;
mod count;
mod equality;
mod evaluate;
mod facts;
mod known;
mod level;
mod matching;
mod mentions;
mod numbers;
mod positive;
mod proposition;
mod quote;
mod ranks;
mod reads;
mod rule_stands;
mod rules;
mod run;
mod shape;
mod termination;
mod typed;
mod typing;
mod unify;
mod value;
mod writes;

pub use action::{Ran, Reason, Verdict};
pub use admit::{Admitted, Kernel, Refused, Shown};
pub use check::Check;
pub use class::{Answer, Answered, Held, TypeClass};
pub use count::{Apart, Fault, FaultKind, Faults, Later, Raised, Standing, Subject};
pub use evaluate::Arm;
pub use facts::{Facts, Node, Ranks};
pub use level::{Found, Level};
pub use luminus_structures::Stacks;
pub use matching::{BranchPart, Hypothesis, Motive, Offer, Respects, RespectsPart, Taking};
pub use quote::{
    Escape, Renaming, Target as QuoteTarget, quote, quote_abstracting, quote_naming, quote_renamed,
};
pub use ranks::LeastRanks;
pub use rule_stands::{Rank, RuleRefused, rule_stands};
pub use rules::{Rule, Rules, Symbol};
pub use run::{
    Collection, Conversion, KindQuestion, Limits, Part, Refusal, Run, Shortcuts, Tuning, Wrong,
};
pub use shape::{
    Arms, Asked, BinderShape, Body, BodyShape, DefaultShape, Differs, EliminationShape, HeadShape,
    LiteralShape, Mentioned, NeutralShape, SequenceReader, Shape, Shaped, Sign, StatementShape,
};
pub use termination::{CycleMention, Passed, goes_down};
pub use typed::{Expected, Fresh, Over, Reads, Typed, Writer, Writes, Writing};
pub use typing::{
    BinderPart, Binding, Binds, DefaultPart, Fields, Numeric, Parameter, Sequence, Telescope,
};
pub use unify::Equation;
pub use value::{
    Arguments, Checkpoint, Closure, Environment, Flexible, Instance, Local, Neutral, Refinement,
    Region, Rigid, Suspended, Tuple, Value,
};
pub use writes::Statements;
