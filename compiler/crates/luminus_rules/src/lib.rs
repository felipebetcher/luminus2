//! The rules of the language, once, and the blocks of a run that stood.

// The questions of the head of a value asked as it stands, until this
// crate asks them of `Settled` (`luminus_conversion`, `weak_head.rs`).

mod admitted;
mod check;
mod copies;
mod crossing;
mod declaring;
mod ends;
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
        Acts, AskedBy, Binder, BinderLevel, Binders, Block, BranchNames, Case, CaseAt, Checkable,
        Class, ConstructorNumber, Declaration, Default, Depth, Ending, Ends, Form, FractionLaw,
        FreezeError, Giving, Holds, Index, Inferable, Inside, Instruction, Judgment, Kind, Kinded,
        Known, Log, Measure, Member, Memory, Name, Named, NumberOf, Opened, Operation, Polarities,
        Polarity, Primitive, Read, RepWord, SequenceStatement, Site, Stating, Table, TagWidth,
        Target, Term, Unknown,
    };
}

pub use luminus_values::enumerations;
pub(crate) use luminus_values::{evaluate, value};

pub use admitted::{Admissions, Admitted, AdmittedBlocks, Lemmas, Refused, Shown};
pub use check::Check;
pub use copies::{Copied, Copies, CopiesWalked, CopyFails, Crossed, Cycles, Stopped};
pub use crossing::{Crossing, CrossingRefused, Place, Prototype};
pub use declaring::{ExternalStated, ExternalWritten, WrittenRefused};
pub use ends::{
    BlockEnd, ErrorsSaid, ErrorsSaidMark, Frozen, Judged, MemberEnd, MemberEnded, MemberOwed,
    Reads, StatementEnded,
};
pub use evaluate::Arm;
pub use luminus_conversion::addresses::AddressStep;
pub use luminus_conversion::built::Built;
pub use luminus_conversion::class::{Answer, Answered, Held, TypeClass};
pub use luminus_conversion::computation::{Classes, Matched};
pub use luminus_conversion::convert::{AsItStands, No, RestsOn};
pub use luminus_conversion::goals::Asked;
pub use luminus_conversion::goals::Differs;
pub use luminus_conversion::goals::GoalHead;
pub use luminus_conversion::goals::GoalRead;
pub use luminus_conversion::goals::GoalReading;
pub use luminus_conversion::goals::Opens;
pub use luminus_conversion::goals::Sign;
pub use luminus_conversion::goals::Stops;
pub use luminus_conversion::judgment::{
    Bound as Reached, DepthBinder, FactRead, JudgedFacts, Judgment, Premises,
};
pub use luminus_conversion::layer::Converting;
pub use luminus_conversion::layout::CType;
pub use luminus_conversion::layout::TagBytes;
pub use luminus_conversion::layout_node::{LayoutNode, ScalarKind};
pub use luminus_conversion::numbers::Numeric;
pub use luminus_conversion::reading::{
    HeldGoal, HeldReading, Reading, Related, Relation, Source, StandsFor,
};
pub use luminus_conversion::telescope::Telescope;
pub use luminus_conversion::undecided::Conversion;
pub use luminus_conversion::undecided::{Blocked, Comparison, Undecided};
pub use luminus_conversion::unify::Equation;
pub use luminus_conversion::values_of::{ValuesAt, ValuesOf};
pub use luminus_count::action::{Ran, Reason};
pub use luminus_count::here::{Here, Standing};
pub use luminus_count::layer::Counting;
pub use luminus_count::log::{
    Began, Computes, Fault, Faults, FoundFor, Logged, MarkInside, Nowhere, StatementDepth, StuckAt,
    Subject, WalkGave, WalkHeld,
};
pub use luminus_count::logged::LoggedEvent;
pub use luminus_count::replay::compiled::Copy;
pub use luminus_count::replay::compiled::Demanded;
pub use luminus_structures::Stacks;
pub use luminus_typing::binders::{
    AskingBinder, AskingBody, AskingDefault, AskingFunctionBinder, AskingFunctionDefault,
    AskingResult, Binders, BindersStep, BindersWaits, Closing, Entered, Function, FunctionStep,
    FunctionTypeStep, FunctionTyped, FunctionWaits, OfFunctionType, OfTupleType, TupleTypeStep,
};
pub use luminus_typing::brackets::Driver;
pub use luminus_typing::brackets::Later;
pub use luminus_typing::call::{
    Ahead, Asking, AskingAgain, CallStep, CallWaits, GivenLast, OthersWalked, Parameter,
};
pub use luminus_typing::cell_views::{ViewPart, ViewedPart};
pub use luminus_typing::cells::{
    Alone, CutPart, CutThroughPart, FieldAt, FieldCell, MendPart, MendThroughPart, Piece,
    SizedPart, Through,
};
pub use luminus_typing::decided::{Decided, Goal};
pub use luminus_typing::declarations::{
    Declared, DeclaringType, Defined, DefiningBody, Formed, Forming,
};
pub use luminus_typing::divided::DividedPieces;
pub use luminus_typing::entries::Showing;
pub use luminus_typing::equality::Ap;
pub use luminus_typing::equality::ApPart;
pub use luminus_typing::equality::Cast;
pub use luminus_typing::equality::CastPart;
pub use luminus_typing::forms::Statements;
pub use luminus_typing::forms::{
    BinderPart, Binding, DeclaringBinding, DefaultPart, Fields, ReadingType, Sequence,
    SequenceEnds, SequenceMark, Valued,
};
pub use luminus_typing::holds::{Below, Candidates, HeldWhere, HoldsQuestion};
pub use luminus_typing::in_attempt::InAttempt;
pub use luminus_typing::join::{
    DeclaringJoin, DeclaringLabel, JoinBinding, JoinFunction, LabelBinding, LabelEntry, LabelTyped,
};
pub use luminus_typing::layer::{Checkpoint, Typing};
pub use luminus_typing::matching::{
    AskingBranch, AskingBranchAt, AskingHypothesis, AskingMotive, AskingRespects, AskingRest,
    AskingStated, BranchPart, BranchWaits, Exclusion, Hypothesis, MatchEnds, Motive, OfMatch,
    OfTake, Offer, Rest, RestStep, SplitKind, SplitStep, Stated, StatedWaits, Taking,
};
pub use luminus_typing::owed::{Owed, OwedMade, Unmet};
pub use luminus_typing::parts::{PartAsking, PartAt, PartRests, PartStep, PartWaits, Parts};
pub use luminus_typing::quote::{
    Abstracted, ClosedBinder, Escape, Renaming, Restricts, Target as QuoteTarget, quote,
    quote_abstracting, quote_naming, quote_settled,
};
pub use luminus_typing::search::{Probe, ProbeAsked, ProbesInTurn};
pub use luminus_typing::shape::{
    Application, Arms, BinderShape, Body, BodyShape, DefaultShape, EliminationShape, HeadShape,
    LiteralShape, Mentioned, NeutralShape, SequenceReader, Shape, Shaped, StatementShape, Step,
};
pub use luminus_typing::tags::{Tag, TagPart};
pub use luminus_typing::termination::{
    AwaitedBody, AwaitedSignature, CycleMention, Handed, Passed, goes_down, progresses, waits,
};
pub use luminus_typing::typed::{Checked, CheckedWaits, Expected, HoldsWhat, Mismatched, Typed};
pub use luminus_typing::waiting::Fitted;
pub use luminus_typing::waiting::GoesOn;
pub use luminus_typing::waiting::Next;
pub use luminus_typing::waiting::Waiting;
pub use luminus_values::evaluate::State as Machine;
pub use luminus_values::levels::{Found, Level};
pub use luminus_values::numbers::integer_spelling;
pub use luminus_work::builder::Fresh;
pub use luminus_work::builder::{FailedMember, NotFrozen, Writer};
pub use luminus_work::certificate::{Reach, Read, Unrefuted, reach, refutes};
pub use luminus_work::entries::Leaned;
pub use luminus_work::entries::Made;
pub use luminus_work::entries::MadeAs;
pub use luminus_work::entries::Numbered;
pub use luminus_work::entries::Verdict;
pub use luminus_work::layer::{Layer, Nesting, Work};
pub use luminus_work::rules_in_force::{
    Assignment, InForce, InForceForBlock, Rule, Rules, RulesByBlock, Status, Symbol,
};
pub use luminus_work::run::CopyStopped;
pub use luminus_work::run::FaultKind;
pub use luminus_work::run::Spot;
pub use luminus_work::run::{
    Budget, Collection, Differ, Given, KindQuestion, Limits, Refusal, Replayed, Shortcuts, Tuning,
    Woken, Wrong,
};
pub use luminus_work::stated::{RowsByBlock, RowsInForce, StatedRow, StatedRows, Unanswered};
pub use luminus_writer::applied::Callee;
pub use luminus_writer::applied::{ConstructorAt, RecordFields};
pub use luminus_writer::layer::Writing;
pub use luminus_writer::proof::{
    DecidedPart, PartBinder, ProofBinder, ProofCase, ProofPart, ProofStep, TakenOver,
};
pub use luminus_writer::writes::{ClosedGoal, Late, Reserved};
pub use luminus_writer::{Rank, RuleRefused, Stood};
pub use value::{
    Addressed, Arguments, Blocking, Closure, Environment, Flexible, Instance, Local, MetMark,
    Neutral, ReadUnder, ReadingStart, Refinement, Region, Rigid, StuckOn, Suspended, Tuple, Value,
};
