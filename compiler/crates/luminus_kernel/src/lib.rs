//! The rules of the language, once, and the check of a finished definition.

mod oracle;
mod rules;
mod writer;

pub use luminus_structures::Stacks;
pub use oracle::admit::{
    Admitted, AdmittedBlocks, Declared, DeclaringType, DefiningBody, Kernel, Refused, Shown,
    rows_stated,
};
pub use rules::action::{Leaned, Ran, Reason, Verdict};
pub use rules::binders::{
    AskingBinder, AskingBody, AskingDefault, AskingFunctionBinder, AskingFunctionDefault,
    AskingResult, Binders, BindersStep, BindersWaits, Closing, Entered, Function, FunctionStep,
    FunctionTypeStep, FunctionTyped, FunctionWaits, OfFunctionType, OfTupleType, TupleTypeStep,
};
pub use rules::built::Built;
pub use rules::call::{
    Asking, AskingAgain, CallStep, CallWaits, GivenLast, OthersWalked, Parameter,
};
pub use rules::cell_views::{ViewPart, ViewedPart};
pub use rules::cells::{AddressStep, CutPart, FieldAt, FieldCell, MendPart, Piece, SizedPart};
pub use rules::certificate::{Reach, Read, Unrefuted, reach, refutes};
pub use rules::check::{Check, Checkpoint};
pub use rules::class::{Answer, Answered, Answering, Held, TypeClass};
pub use rules::computation::{Classes, Matched};
pub use rules::convert::{AsItStands, No, RestsOn};
pub use rules::copies::{
    Copied, Copies, CopiesWalked, Copy, CopyFails, CopyStopped, Crossed, Cycles, Demanded, Stopped,
};
pub use rules::count::{
    Aside, Began, Computing, DefinitionWalk, Fault, FaultKind, Faults, GivenToName, Holds, InFront,
    Later, Logged, PartWalk, Raised, Resuming, Spot, Standing, StatementDepth, StuckAt, Subject,
};
pub use rules::crossing::{CType, Crossing, CrossingRefused, Place, Prototype};
pub use rules::decided::{Decided, Goal};
pub use rules::divided::DividedPieces;
pub use rules::entries::{Made, MadeAs, Numbered, Showing};
pub use rules::enumerations;
pub use rules::equality::{Ap, ApPart, Cast, CastPart};
pub use rules::evaluate::Arm;
pub use rules::facts::{Edge as LevelEdge, Facts, Ranks};
pub use rules::holds::{Below, Candidates, HeldWhere, HoldsQuestion};
pub use rules::join::{
    DeclaringJoin, DeclaringLabel, JoinBinding, JoinFunction, LabelBinding, LabelEntry, LabelTyped,
};
pub use rules::judgment::{
    Bound as Reached, DepthBinder, Fact, FactRead, JudgedFacts, Judgment, Premises,
};
pub use rules::layout::TagBytes;
pub use rules::layout_node::{LayoutNode, ScalarKind};
pub use rules::level::{Found, Level};
pub use rules::matching::{
    AskingBranch, AskingBranchAt, AskingHypothesis, AskingMotive, AskingRespects, AskingRest,
    AskingStated, BranchPart, BranchWaits, Exclusion, Hypothesis, MatchEnds, Motive, OfMatch,
    OfTake, Offer, Rest, RestStep, SplitKind, SplitStep, Stated, StatedWaits, Taking,
};
pub use rules::numbers::Numeric;
pub use rules::numbers::integer_spelling;
pub use rules::parts::{PartAsking, PartAt, PartRests, PartStep, PartWaits, Parts};
pub use rules::reading::{Reading, Related, Relation, Source, StandsFor};
pub use rules::rules_in_force::{Assignment, InForce, Rule, Rules, RulesByBlock, Status, Symbol};
pub use rules::run::{
    Budget, Collection, Conversion, Differ, Given, KindQuestion, Limits, Part, Refusal, Replayed,
    Shortcuts, Tuning, Woken, Wrong,
};
pub use rules::shape::{
    Application, Arms, Asked, BinderShape, Body, BodyShape, DefaultShape, Differs,
    EliminationShape, GoalHead, GoalRead, GoalReading, HeadShape, LiteralShape, Mentioned,
    NeutralShape, Opens, SequenceReader, Shape, Shaped, Sign, StatementShape, Step, Stops,
};
pub use rules::stated::{RowsByBlock, RowsInForce, StatedRow, StatedRows};
pub use rules::tags::{Tag, TagPart};
pub use rules::termination::{
    AwaitedBody, AwaitedSignature, CycleMention, Descent, Handed, Passed, goes_down,
};
pub use rules::tries::Tried;
pub use rules::typed::{
    Checked, CheckedWaits, Expected, Fresh, Frozen, HoldsWhat, Mismatched, Typed, Work,
};
pub use rules::typing::Statements;
pub use rules::typing::{
    BinderPart, Binding, DeclaringBinding, DefaultPart, Fields, ReadingType, Sequence,
    SequenceEnds, Telescope, Valued,
};
pub use rules::undecided::{
    AsAsked, AtLast, Blocked, Comparison, Fitted, GoesOn, Next, Undecided, Waiting,
};
pub use rules::unify::Equation;
pub use rules::value::{
    Arguments, Closure, Environment, Flexible, Instance, Local, Neutral, ReadUnder, ReadingStart,
    Refinement, Region, Rigid, Suspended, Tuple, Value,
};
pub use writer::applied::Callee;
pub use writer::builder::{NotFrozen, Writer};
pub use writer::logged::LoggedEvent;
pub use writer::proof::{
    DecidedPart, PartBinder, ProofBinder, ProofCase, ProofPart, ProofStep, TakenOver,
};
pub use writer::quote::{
    Abstracted, ClosedBinder, Escape, Renaming, Restricts, Target as QuoteTarget, quote,
    quote_abstracting, quote_naming, quote_renamed, quote_settled,
};
pub use writer::ranks::LeastRanks;
pub use writer::rule_stands::{Rank, RuleRefused, Stood, rule_stands};
pub use writer::search::Probe;
pub use writer::writes::{ConstructorAt, Late, Reserved};
