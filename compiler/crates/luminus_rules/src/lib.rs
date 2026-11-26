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

extern crate self as luminus_rules;

pub use luminus_rule::{ContentOrder, Datum, Identity, PlacedNowhere, waits};

mod datum;
mod declared;
mod driving;
pub mod engine;
mod indices;
mod listing;
mod requests;
mod runs;
mod verbs;

pub use datum::{
    Datum, DecidedHole, Descriptions, Erased, Hole, Made, Name, NoRule, Place, Refusal, Stage,
    TakenBack, Word, refusal, refused,
};
pub use declared::{
    Action, Choice, Description, Fact, FactLaw, Fallback, Feature, Kind, Lattice, Placed, Question,
    ReadAsTold, ReadWhole, Shape, Single, Solution, Total, Unowned,
};
pub use driving::{Conflict, Met, RunMeasure, Runs, Waited, run_measure};
pub use indices::{Indices, LoopOver, Slice, indices, loop_over};
pub use listing::{
    Any, ByFact, ByQuestion, Guard, Language, Listed, Listing, NeverGuard, Nothing, NothingIn, Of,
    Pattern, Performs, Reading, Rules, RunFrame, Tables, Tries, Unguarded, Within, by_fact,
    by_question,
};
pub use luminus_structures::{
    Arena, Array, Boxed, ContentOrder, Contents, Dictionary, Identity, InText, Kept, LocalStore,
    NamesLocalStore, NoStores, Shareable, Stores, contents,
};
pub use requests::{
    Attempt, BlockFact, Handed, KnownBy, Tells, Through, ask, at_least, attempt, bound, decide,
    description, final_value, handed, head, hole, in_order, known_by, owned, post, require,
    settled, tell, tells, whole_value,
};
pub use runs::{
    Begins, Begun, Call, Chain, Driven, Entry, Frame, FrozenArray, FrozenList, FrozenMap, Fuel,
    HELD_BUCKETS, HereRegion, HoldsNoRegion, InRun, Mark, Outlives, Paused, Pushed,
    ReadDescription, ReadInOrder, Region, RegionMeasure, Root, Run, Spends, Spent, Start, Waitable,
    Waiting, begin, drive, held_bucket, held_of_bucket, region, region_in_use, region_measure,
    take_up, taken,
};
pub use verbs::{Acting, Owned, Posed, Reply, Request, Until, Verb, posed};
