//! Whether a type has one value, which every value of it is
//! (`language/theory.md`, What a type is made of; Conversion and
//! equality: Eta, Propositions and Tokens): conversion reads it of the type
//! of two values that wait, and the mend of what a token holds.
//!
//! - A proposition has one: two proofs of it convert.
//! - A token has one: a value of an `external` former of `tracked Type`
//!   none of whose binders has the sort `tracked Type`.
//! - A tuple type, and a `type` of one constructor and no index that is
//!   no quotient, has one where each field has one, at any mark: a value
//!   converts with its constructor applied to its projections (Eta). So a
//!   tuple type or a record of no field has one.
//! - A function type has one where its result has one, by eta.
//! - A `match` that waits has one where each branch has one.
//! - A sort, a `type` of several constructors or of an index, and a
//!   variable whose sort is not `proposition Type` have more.
//!
//! A `type` met again inside its own fields has no value built of them,
//! and so not one: the least answer, which a round keeps.
//!
//! Time: O(1) for a leaf past the reads of the declared type it names.

use luminus_terms::{Class, Declaration};

use super::{Next, Property, Shape, Then, Walk};
use crate::values::{Global, Instance, Node, Value};
use crate::waiting::RunFromPlain;
use crate::waiting::Work;
use crate::world::Wrong;

impl Walk<'_, '_> {
    /// Whether a type the walk reads without its parts has one value.
    pub(super) fn one_value_leaf(
        &self,
        work: &mut Work<'_>,
        type_: Value,
        shape: Shape,
    ) -> Result<Next, Wrong> {
        let one = match shape {
            Shape::Sort => false,
            Shape::Function { closure, .. } => {
                let mut values = Vec::new();
                let mut context = self.asked.context;
                for _ in 0..self.reader.binders(closure) {
                    let binder = self
                        .reader
                        .binder_type_slice(closure, &values)
                        .driven(work)?;
                    values.push(self.store().variable(self.world.depth(context)));
                    context = self.world.bind(context, binder, None);
                }
                let result = self.reader.result_slice(closure, &values).driven(work)?;
                return Ok(Next::Ask(
                    vec![self.part(Property::OneValue, result, context)],
                    Then::Same,
                ));
            }
            Shape::Declared {
                global,
                instance,
                arguments,
            } => match self.stated_class(work, global, instance, arguments)? {
                Some(Class::Proposition) => true,
                Some(Class::Tracked) => self.token_former(work, global, instance)?,
                _ => false,
            },
            Shape::Ahead {
                global,
                instance,
                arguments,
            } => self.stated_class(work, global, instance, arguments)? == Some(Class::Proposition),
            Shape::Waiting | Shape::Branches { .. } => {
                self.waiting_sort(work, type_, self.asked.context)?
                    == Some(Some(Class::Proposition))
            }
            Shape::Tuple(_) | Shape::Former { .. } | Shape::Standing(_) => {
                return Err(Wrong::Malformed);
            }
        };
        Ok(Next::Answer(u64::from(one)))
    }

    /// Whether a `type` at its key has one value by what it is, before
    /// its fields: a proposition has, and a `type` that is no record has
    /// not. None for a record, which has one where each field has.
    pub(super) fn one_value_of_former(&self, former: Global, stated: Option<Class>) -> Option<u64> {
        if stated == Some(Class::Proposition) {
            return Some(1);
        }
        let record = match self.constructors(former)[..] {
            [constructor] => self.reader.record_fields(constructor).is_some(),
            _ => false,
        };
        (!record).then_some(0)
    }

    /// Whether a declared former is an `external` none of whose binders
    /// has the sort `tracked Type`: its values, of `tracked Type`, are
    /// tokens of one value.
    fn token_former(
        &self,
        work: &mut Work<'_>,
        global: Global,
        instance: Instance,
    ) -> Result<bool, Wrong> {
        if !matches!(
            self.reader.declaration(global),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let declared = self.reader.declared_type(global, instance).driven(work)?;
        let Node::FunctionType { closure, .. } = self
            .store()
            .node(self.reader.weak_head(declared).driven(work)?)
        else {
            return Ok(true);
        };
        let mut reader = self.reader;
        let mut values = Vec::new();
        for _ in 0..self.reader.binders(closure) {
            let binder = reader.binder_type_slice(closure, &values).driven(work)?;
            if let Node::Sort {
                class: Some(Class::Tracked),
                ..
            } = self.store().node(reader.weak_head(binder).driven(work)?)
            {
                return Ok(false);
            }
            let (inside, variable) = reader.bound(binder);
            reader = inside;
            values.push(variable);
        }
        Ok(true)
    }
}
