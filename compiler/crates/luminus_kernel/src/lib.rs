//! The rules of the language, once, and the check of a finished definition.

#![feature(coroutines, coroutine_clone)]
// The walk of the typing, under the machine's step, nests deeper than the
// default bound of the instances the compiler makes of generic code.
#![recursion_limit = "256"]

mod oracle;
mod rules;
mod writer;

pub use luminus_structures::Stacks;

pub use luminus_checker::certificate::{Reach, Read, Unrefuted, reach, refutes};
pub use luminus_terms::crossing::{CType, CrossingRefused, Place, Prototype};
pub use oracle::admit::{Admitted, AdmittedBlocks, Declared, Kernel, Refused, Shown};
pub use oracle::facts::{Facts, Node, Ranks, SearchesRanks};
pub use oracle::tries::Tried;
pub use rules::action::{Leaned, Ran, Reason, Verdict};
pub use rules::built::Built;
pub use rules::check::{Check, Checkpoint};
pub use rules::class::{Answer, Answered, Held, TypeClass};
pub use rules::computation::Matched;
pub use rules::convert::{No, RestsOn};
pub use rules::copies::{
    Copied, Copies, CopiesWalked, Copy, CopyFails, Crossed, Cycles, Demanded, Stopped,
};
pub use rules::count::{
    Apart, Began, Fault, FaultKind, Faults, Holds, KeptSubject, Later, Raised, Standing,
    StatementDepth, StuckAt, Subject,
};
pub use rules::evaluate::Arm;
pub use rules::extension::Listed;
pub use rules::holds::{Below, Candidates, HeldWhere, HoldsQuestion};
pub use rules::join::JoinBinding;
pub use rules::judgment::{Bound as Reached, DepthBinder, FactAsked, JudgedFacts, Judgment};
pub use rules::level::{Found, Level};
pub use rules::matching::{
    BranchPart, Exclusion, Hypothesis, Motive, Offer, Respects, RespectsPart, Stated, Taking,
};
pub use rules::memory::cells::{FieldCell, Piece};
pub use rules::memory::crossing::Crossing;
pub use rules::memory::layout_node::{LayoutNode, ScalarKind};
pub use rules::numbers::Numeric;
pub use rules::numbers::integer_spelling;
pub use rules::reading::{Reading, Related, Relation, Source, StandsFor};
pub use rules::rules_in_force::{Assignment, Rule, Rules, Status, Symbol};
pub use rules::run::{
    Budget, Collection, Conversion, Differ, KindQuestion, Limits, Part, Refusal, Run, Shortcuts,
    Tuning, Woken, Wrong,
};
pub use rules::shape::{
    Application, Arms, Asked, BinderShape, Body, BodyShape, DefaultShape, Differs,
    EliminationShape, GoalHead, HeadShape, LiteralShape, Mentioned, NeutralShape, SequenceReader,
    Shape, Shaped, Sign, StatementShape, Step,
};
pub use rules::termination::{CycleMention, Handed, Passed, goes_down};
pub use rules::typed::{Expected, HoldsWhat, Mismatched, Over, Reads, Typed, Walked, Writing};
pub use rules::typing::Statements;
pub use rules::typing::{
    Argument, BinderPart, Binding, Binds, DefaultPart, Fields, Parameter, Sequence, Telescope,
};
pub use rules::unify::Equation;
pub use rules::value::{
    Arguments, Closure, Environment, Flexible, Instance, Local, Neutral, ReadUnder, ReadingStart,
    Refinement, Region, Rigid, Suspended, Tuple, Value,
};
pub use writer::applied::Callee;
pub use writer::builder::{Fresh, Writer};
pub use writer::proof::{DecidedPart, PartBinder, ProofBinder, ProofCase, ProofPart, ProofStep};
pub use writer::quote::{
    Escape, Renaming, Target as QuoteTarget, quote, quote_abstracting, quote_naming, quote_renamed,
    quote_settled,
};
pub use writer::ranks::LeastRanks;
pub use writer::rule_stands::{Rank, RuleRefused, Stood, rule_stands, rules};
pub use writer::search::Probe;
pub use writer::writes::{ConstructorAt, Late, Reserved, Writes};
