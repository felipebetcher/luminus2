//! What a feature is written against: the verbs a rule hands the engine,
//! the replies it gets back, what a question and a fact declare, and the
//! listing that puts a language together. The engine (`machine`) runs any
//! listing and knows no feature; a feature sees this crate and no other
//! of the engine.

#![feature(
    coroutine_trait,
    const_type_name,
    associated_type_defaults,
    auto_traits,
    negative_impls,
    min_specialization,
    rustc_attrs,
    coroutines,
    coroutine_clone,
    fn_traits,
    unboxed_closures
)]
#![allow(internal_features)]

pub use luminus_rule::{Identity, waits};

mod declared;
mod driving;
mod indices;
mod listing;
mod requests;
mod runs;
mod values;
mod verbs;

pub use declared::{
    Action, ActionOnView, Declared, Declares, Equation, Fact, FactLaw, Feature, Join, Kind, Law,
    OrderOfRuns, Performed, Question, ReadAsTold, ReadWhole, ReadsAbsence, Shape, Stage, Union,
    Unowned, ViewBinding,
};
pub use driving::{Met, RunMeasure, Runs, run_measure};
pub use indices::{Indices, LoopOver, Slice, indices, loop_over};
pub use listing::{
    Any, ByFact, ByQuestion, Candidate, FrameRef, Guard, Joining, Language, Listed, Listing,
    NeverGuard, Nothing, NothingIn, Of, Pattern, Performs, PerformsReading, Reading, Rules,
    RunFrame, Step, Tables, Tries, Unguarded, Within, by_fact, by_question,
};
pub use luminus_structures::{Arena, Array, Boxed, Dictionary, Kept, Shareable};
pub use requests::{
    AnyFilled, AsTheyAre, Attempt, BlockFact, EveryValue, Leading, Once, Tells, Under, any_filled,
    as_they_are, ask, ask_on, asked, at_least, attempt, attempt_in, depth, description,
    every_value, fill, final_value, handed, hole, in_force, lead, owned, post, post_on, refusal,
    refused, require, settled_value, symbol, tells, under, variable_type, variable_value,
    whole_value,
};
pub use runs::{
    Begins, Begun, Call, Chain, Cost, Driven, Entry, Frame, FrozenArray, FrozenList, FrozenMap,
    Fuel, HELD_BUCKETS, HereRegion, HoldsNoRegion, InRun, Mark, Outlives, Paused, Pushed, Region,
    RegionMeasure, Root, Run, Spending, Spends, Spent, Start, Waitable, Waiting, begin, drive,
    held_bucket, held_of_bucket, region, region_in_use, region_measure, take_up, taken,
};
pub use values::{Answer, Cell, CellKind, Half, Hole, Leads, Reason, Refusal, Value, ValueId};
pub use verbs::{
    Absence, Acting, Asked, Asking, FactRef, Order, Owned, Reply, Rule, ScopeChange, Told, Uses,
    Verb,
};
