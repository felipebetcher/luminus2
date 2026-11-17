//! What a rule calls that is written over the engine's primitives. This
//! file sees only what `engine.rs` makes public, so nothing here can do
//! what the primitives cannot: it is not a part of the engine to trust,
//! and a rule calls it by the same name as it would a primitive.

use crate::engine::{Cx, Got, Language, Unfold, Value};

impl<L: Language> Cx<L> {
    /// What a value comes to after every step it takes: its weak head.
    /// Time: one question for each step.
    pub fn head(&mut self, value: Value) -> Got<Value> {
        let mut value = value;
        while let Some(next) = self.ask(Unfold { of: value })? {
            value = next;
        }
        Ok(value)
    }
}
