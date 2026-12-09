//! The rules of the language, once, and the blocks of a run that stood.
//!
//! tidy(costless): the modules of the crate and what it exports
//!
//! tidy(scope ends): the rules, whose every walk ends

// The questions of the head of a value asked as it stands, until this
// crate asks them of `Settled` (`luminus_rules_conversion`, `weak_head.rs`).

mod admission;
mod copies;
mod crossing;
mod declaring;
mod known;
mod positive;
mod termination;

/// What whoever drives the rules reads of terms: the frozen block, the
/// forms of a term, its parts and what it declares. Its builder is not
/// here: the rules alone write a term (`Writer`), so a driver that
/// depends on this crate and not on `luminus_terms` writes none.
pub mod terms {
    pub use luminus_terms::arithmetic;
    pub use luminus_terms::{
        Acts, AskedBy, Binder, BinderLevel, Binders, Block, BranchNames, CaseAt, Class,
        ConstructorNumber, Declaration, Default, Depth, Ending, Ends, Failed, Form, FractionLaw,
        FreezeError, Giving, Holds, Index, Inferable, Inside, Instruction, Judgment, Kind, Kinded,
        Known, ListFunction, Log, Measure, Member, Memory, Name, Named, NumberOf, Opened,
        Operation, Polarity, Primitive, Read, RepWord, SequenceStatement, Site, Stating, Table,
        TagWidth, Target, Term, Unknown,
    };
}

pub use luminus_values::enumerations;
pub use luminus_values::limits::Wrong as EvaluationWrong;
pub(crate) use luminus_values::{evaluate, value};

pub use admission::admitted::{Admissions, Admitted, AdmittedBlocks, Lemmas, Refused, Shown};
pub use admission::check::Check;
pub use admission::ends::{
    BlockEnd, ErrorsSaid, ErrorsSaidMark, Frozen, Judged, MemberEnd, MemberEnded, MemberOwed,
    Reads, StatementEnded,
};
pub use copies::{BuildStopped, BuildWalked, CopiesWalked, CopyFails, Crossed, Cycles, Root};
pub use crossing::{CrossingRefused, Place, refusals};
pub use declaring::{ExternalStated, ExternalWritten, WrittenRefused};
pub use evaluate::Arm;
pub use luminus_copies::{Copies, Prototype};
pub use luminus_rules_block_in_work::builder::Fresh;
pub use luminus_rules_block_in_work::builder::{FailedMember, NotFrozen, Writer};
pub use luminus_rules_block_in_work::certificate::{Reach, Unrefuted, reach, refutes};
pub use luminus_rules_block_in_work::entries::Leaned;
pub use luminus_rules_block_in_work::entries::MadeAs;
pub use luminus_rules_block_in_work::entries::Verdict;
pub use luminus_rules_block_in_work::layer::{Layer, Nesting, Steps};
pub use luminus_rules_block_in_work::rules_in_force::{
    InForce, InForceForBlock, Rule, Rules, RulesByBlock,
};
pub use luminus_rules_block_in_work::run::CopyStopped;
pub use luminus_rules_block_in_work::run::FaultKind;
pub use luminus_rules_block_in_work::run::Spot;
pub use luminus_rules_block_in_work::run::{
    Budget, Collection, Differ, Events, KindQuestion, Limits, Refusal, Replayed, Shortcuts, Tuning,
    Woken, Wrong,
};
pub use luminus_rules_block_in_work::stated::{
    RowsByBlock, RowsInForce, StatedRow, StatedRows, Unanswered,
};
pub use luminus_rules_conversion::addresses::AddressStep;
pub use luminus_rules_conversion::arithmetic::held_reading::{HeldGoal, HeldMark, HeldReading};
pub use luminus_rules_conversion::arithmetic::propositions::Relation;
pub use luminus_rules_conversion::arithmetic::reader::{Reading, Source, StandsFor};
pub use luminus_rules_conversion::built::Built;
pub use luminus_rules_conversion::class::{Answer, Held, TypeClass};
pub use luminus_rules_conversion::comparison::questions::AsItStands;
pub use luminus_rules_conversion::comparison::readings::No;
pub use luminus_rules_conversion::computation::{Classes, Matched};
pub use luminus_rules_conversion::goals::Asked;
pub use luminus_rules_conversion::goals::GoalHead;
pub use luminus_rules_conversion::goals::Opens;
pub use luminus_rules_conversion::goals::Sign;
pub use luminus_rules_conversion::goals::Stops;
pub use luminus_rules_conversion::goals::goal_head;
pub use luminus_rules_conversion::judgment::{FactRead, JudgedFacts, Judgment, Premises};
pub use luminus_rules_conversion::layer::ConversionReads;
pub use luminus_rules_conversion::layer::HoldsConverting;
pub use luminus_rules_conversion::numbers::Numeric;
pub use luminus_rules_conversion::telescope::Telescope;
pub use luminus_rules_conversion::undecided::Conversion;
pub use luminus_rules_conversion::undecided::{Blocked, Comparison, Undecided};
pub use luminus_rules_conversion::unify::Equation;
pub use luminus_rules_conversion::values_of::ValuesAt;
pub use luminus_rules_layout::{
    LayoutNode, ScalarKind, TagBytes, lanes_counted, lanes_of_count, layout_node, lays_out,
    scalar_kind, tag_bytes,
};
pub use luminus_rules_typing::binders::KindStated;
pub use luminus_rules_typing::binders::{BindersStep, Closing, FunctionStep};
pub use luminus_rules_typing::brackets::Driver;
pub use luminus_rules_typing::brackets::Later;
pub use luminus_rules_typing::call::{Ahead, Asking, CallStep, Parameter};
pub use luminus_rules_typing::cell_views::{ViewPart, ViewedPart};
pub use luminus_rules_typing::cells::cut_and_mend::{
    Alone, CutPart, CutThroughPart, MendPart, MendThroughPart, Piece, Through,
};
pub use luminus_rules_typing::cells::fields::{FieldAt, FieldCell};
pub use luminus_rules_typing::cells::lists_and_arrays::SizedPart;
pub use luminus_rules_typing::declarations::{Declared, Defined};
pub use luminus_rules_typing::divided::DividedPieces;
pub use luminus_rules_typing::equality::ApPart;
pub use luminus_rules_typing::equality::CastPart;
pub use luminus_rules_typing::forms::binders::{BinderPart, DefaultPart};
pub use luminus_rules_typing::holds::{Below, Candidates, HeldWhere, HoldsQuestion};
pub use luminus_rules_typing::in_attempt::InAttempt;
pub use luminus_rules_typing::join::{JoinBinding, LabelBinding};
pub use luminus_rules_typing::kernel::scope::Sequence;
pub use luminus_rules_typing::kernel::types::Fields;
pub use luminus_rules_typing::layer::{
    End, HoldsTyping, Kind, Levels, Stack, Typing, attempt, attempts,
};
pub use luminus_rules_typing::matching::{
    BranchPart, Exclusion, Hypothesis, MatchEnds, Motive, OfMatch, Offer, RestStep, SplitKind,
    SplitStep, Stated,
};
pub use luminus_rules_typing::owed::Owed;
pub use luminus_rules_typing::parts::{PartStep, Parts};
pub use luminus_rules_typing::quote::{
    ClosedBinder, Escape, Renaming, Restricts, Target as QuoteTarget, quote_abstracting,
    quote_naming,
};
pub use luminus_rules_typing::reads::TypingReads;
pub use luminus_rules_typing::search::{Probe, ProbeAsked, ProbesInTurn};
pub use luminus_rules_typing::shape::{
    DefaultShape, EliminationShape, HeadShape, LiteralShape, Mentioned, NeutralShape, Shape, Step,
};
pub use luminus_rules_typing::tags::TagPart;
pub use luminus_rules_typing::termination::arguments::{Passed, progresses, waits};
pub use luminus_rules_typing::termination::bodies::{AwaitedBody, AwaitedSignature};
pub use luminus_rules_typing::termination::recursion::CycleMention;
pub use luminus_rules_typing::typed::{Checked, Expected, Mismatched, Typed};
pub use luminus_rules_typing::waiting::Fitted;
pub use luminus_rules_typing::waiting::GoesOn;
pub use luminus_rules_typing::waiting::Next;
pub use luminus_rules_typing::waiting::Waiting;
pub use luminus_rules_typing::writes::MadeAhead;
pub use luminus_rules_use_count::CountReads;
pub use luminus_rules_use_count::action::Reason;
pub use luminus_rules_use_count::faults::{Fault, StuckAt};
pub use luminus_rules_use_count::here::Standing;
pub use luminus_rules_use_count::layer::{HoldsCounting, ReadsCountKept};
pub use luminus_rules_use_count::log::{
    Began, FoundFor, MarkInside, Nowhere, StatementDepth, Subject, WalkGave, WalkHeld,
};
pub use luminus_rules_use_count::paths;
pub use luminus_rules_writer::applied::Callee;
pub use luminus_rules_writer::applied::{ConstructorAt, RecordFields};
pub use luminus_rules_writer::layer::HoldsWriting;
pub use luminus_rules_writer::proof::{
    DecidedPart, PartBinder, ProofBinder, ProofCase, ProofPart, ProofStep, TakenOver,
};
pub use luminus_rules_writer::writes::{ClosedGoal, Late, Reserved};
pub use luminus_rules_writer::{RuleRefused, Stood};
pub use luminus_structures::Stacks;
pub use luminus_values::numbers::integer_spelling;
pub use value::{
    Addressed, Arguments, Blocking, Environment, Local, LocalsMade, Neutral, ReadUnder,
    ReadingStart, Refinement, Region, StuckOn, Value, ValueForm,
};
