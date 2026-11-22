//! What a feature is written against: the verbs a rule hands the engine,
//! the replies it gets back, what a question and a fact declare, and the
//! listing that puts a language together. The engine (`machine`) runs any
//! listing and knows no feature; a feature sees this crate and no other
//! of the engine.

#![feature(
    coroutine_trait,
    const_type_name,
    associated_type_defaults,
    try_trait_v2,
    auto_traits,
    negative_impls
)]

pub use luminus_rule::{answers, rule, waits};

mod declared;
mod indices;
mod listing;
mod requests;
mod runs;
mod values;
mod verbs;

pub use declared::{Declared, Fact, Feature, Join, Kind, Law, Question, Stage, Unowned};
pub use indices::{Indices, LoopOver, Slice, indices, loop_over};
pub use listing::{
    Any, ByFact, ByQuestion, Candidate, FactOf, FrameRef, Guard, Keys, Listing, NeverGuard,
    Nothing, NothingIn, Of, Pattern, Reading, RuleFor, RuleOf, Rules, Step, Unguarded, Within,
    by_fact, by_question,
};
pub use luminus_structures::{Arena, Array, Boxed, Dictionary, Kept, Shareable};
pub use requests::{
    Attempt, Once, Tells, Under, ask, ask_on, asked, at_least, attempt, depth, fill, final_value,
    hole, in_force, owned, refusal, refused, require, symbol, tells, under, variable_type,
    variable_value,
};
pub use runs::{
    Call, Driven, Entry, Frame, HoldsNoValues, Items, Mark, Paused, Pushed, Run, Start, Values,
    Waitable, Waiting, begin, coroutines_begun, drive, lists_alive, ready, residual, take_up,
    taken, tried, waiting,
};
pub use values::{Answer, Cell, CellKind, Reason, Refusal, Value, ValueId};
pub use verbs::{Asked, Asking, FactRef, Reply, Rule, ScopeChange, Uses, Verb};
