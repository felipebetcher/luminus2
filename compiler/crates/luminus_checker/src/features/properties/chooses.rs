//! Whether a type holds a function type with something chosen at compile
//! time (`language/values.md`, Constants and keys): a function type that
//! runs with a key or a binder of a sort or a family of types
//! (`compile_time::chosen_type`) has no value in the program, and a type
//! holds one where one of its parts does, at any depth, but in a field
//! held `ghost`. The walk is that of every property (`mod.rs`); a leaf
//! answers 1 where it is such a function type, and the parts join by
//! `or`.
//!
//! Time: for a function type, the weak head of each binder's type and of
//! a family's result. Space: the values those make.

use luminus_terms::{Form, Kind, Read};

use super::{Next, Shape, Walk};
use crate::compile_time::chosen_type;
use crate::waiting::RunFromPlain;
use crate::waiting::Work;
use crate::world::Wrong;

impl Walk<'_, '_> {
    /// Whether a type the walk reads without its parts is a function type
    /// that runs with something chosen at compile time.
    pub(super) fn chooses_leaf(&self, work: &mut Work<'_>, shape: Shape) -> Result<Next, Wrong> {
        let Shape::Function {
            kind: Kind::Runs,
            closure,
        } = shape
        else {
            return Ok(Next::Answer(0));
        };
        if let Form::FunctionType { binders, .. } =
            self.world.source(closure.source).form(closure.term)
            && (0..binders.len()).any(|index| binders.get(index).constant)
        {
            return Ok(Next::Answer(1));
        }
        let mut values = Vec::new();
        let mut reader = self.reader;
        for _ in 0..self.reader.binders(closure) {
            let binder = reader.binder_type_slice(closure, &values).driven(work)?;
            if chosen_type(reader, work, binder)? {
                return Ok(Next::Answer(1));
            }
            values.push(self.store().variable(reader.depth));
            reader.depth += 1;
        }
        Ok(Next::Answer(0))
    }
}
