//! What a feature is written against: the verbs a rule hands the engine,
//! the replies it gets back, what a question and a fact declare, and the
//! listing that puts a language together. The engine (`machine`) runs any
//! listing and knows no feature; a feature sees this crate and no other
//! of the engine.

#![feature(coroutine_trait, const_type_name)]

mod declared;
mod listing;
mod values;
mod verbs;

pub use declared::{Declared, Fact, Law, Question, Stage};
pub use listing::{FactOf, FrameRef, Nothing, Questions, RuleOf, Rules, Step};
pub use values::{Answer, Cell, CellKind, Reason, Refusal, Value, ValueId};
pub use verbs::{Asked, Asking, FactRef, Reply, Rule, ScopeChange, Uses, Verb};
