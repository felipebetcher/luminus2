//! What a rule calls that is written over the engine's primitives. This
//! file sees only what `engine.rs` makes public, so nothing here can do
//! what the primitives cannot: it is not a part of the engine to trust,
//! and a rule calls it by the same name as it would a primitive.
//!
//! The primitives are four verbs: `ask`, `tell`, `scope` with `put` for
//! what is in force for an extent, and `attempt`; and two that give the
//! parts of a piece as asked, `part` and `parts`. What a run reads of
//! itself is asked (`Depth`, `TypeAt`, `ValueOf`, `InForce`, `FactsTold`,
//! `NewCell`, `Filled`, `Unfold`); what is put in force is data (`Bind`,
//! `Define`, `Refine`, `Under`, `Context`). Each name below says one of
//! them shortly, where asking would add a `?` to what cannot fail or a
//! type to name.

use std::hash::Hash;

use crate::engine::{
    Asked, Bind, Cell, Context, Cx, Define, Depth, FactsTold, Got, InForce, Language, NewCell, Question, Refine, Scoped, Term, TypeAt, Under,
    Unfold, Value, ValueOf,
};

/// What the engine answers itself never fails: there is no rule to refuse.
const HERE: &str = "the engine answers what a run reads of itself";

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

    /// How many variables are open.
    pub fn depth(&mut self) -> u32 {
        self.ask(Depth).expect(HERE)
    }

    /// The type of the open variable at a level, counted from the outermost.
    pub fn entry(&mut self, level: u32) -> Option<Value> {
        self.ask(TypeAt { level }).expect(HERE)
    }

    /// What a term comes to with the open variables as they are.
    pub fn value(&mut self, term: Term) -> Value {
        self.ask(ValueOf { term }).expect(HERE)
    }

    /// The context of a type in force, where one is.
    pub fn context<C: Copy + Eq + Hash + Send + Sync + 'static>(&mut self) -> Option<C> {
        self.ask(InForce::<C>::new()).expect(HERE)
    }

    /// The facts of `F` told while `of` was answered.
    pub fn told<F: Question + Send + Sync, Q: Question>(&mut self, of: Q) -> Got<Vec<(F, F::Answer)>> {
        self.ask(FactsTold::of(of))
    }

    /// An empty cell, made where the variables open now are.
    pub fn cell(&mut self) -> Cell {
        self.ask(NewCell).expect(HERE)
    }

    /// Runs `inside` with a context in force, or none of its type.
    pub fn within<C: Copy + Eq + Hash + 'static, T>(&mut self, value: Option<C>, inside: impl FnOnce(&mut Cx<L>) -> Got<T>) -> Got<T> {
        self.scope(|cx| {
            cx.put(Context(value))?;
            inside(cx)
        })
    }
}

impl<L: Language> Scoped<'_, L> {
    /// Opens one more variable, of this type, and gives it.
    pub fn bind(&mut self, type_: Value) -> Got<Value> {
        self.put(Bind { type_ })
    }

    /// Opens one more variable, of this type, that is this value.
    pub fn define(&mut self, type_: Value, value: Value) -> Got<()> {
        self.put(Define { type_, value })
    }

    /// Knows an open variable, at a level, as this value.
    pub fn refine(&mut self, level: u32, value: Value) -> Got<()> {
        self.put(Refine { level, value })
    }

    /// Takes the scope a part was asked in.
    pub fn under<Q: Question>(&mut self, part: &Asked<Q>) {
        self.put(Under(part)).expect(HERE)
    }
}
