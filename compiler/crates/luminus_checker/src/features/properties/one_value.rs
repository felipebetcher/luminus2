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
//! **The one value a term builds** (`OneValueBuilt`), which a hole the
//! source leaves out is (`language/proofs.md`, Decided holes, One value):
//! a tuple type, and a `type` of one constructor and no index that is no
//! quotient, each of whose fields has one built so, at any mark. A
//! proposition stated so is read by its fields too, so `Unit` has one
//! and `Empty` none. A sort, a function type, a token, a declared former,
//! a variable and a `match` that waits have no term that builds their one
//! value, though some have one: no constructor stands at their head.
//!
//! Time: O(1) for a leaf past the reads of the declared type it names.

use luminus_terms::{Class, Declaration, Known};

use super::{Next, Property, Shape, Then, Walk};
use crate::values::{Global, Instance, Node, Value, Values as ValueList};
use crate::world::Wrong;
use luminus_rules::{InRun, waits};

impl Walk<'_, '_> {
    /// Whether a type the walk reads without its parts has one value.
    #[waits]
    pub(super) fn one_value_leaf(self, type_: Value, shape: Shape) -> Result<Next, Wrong> {
        let one = match shape {
            Shape::Sort => false,
            Shape::Function { closure, .. } => {
                let mut values: &[Value] = &[];
                let mut context = self.asked.context;
                for _ in 0..self.reader.binders(closure) {
                    let binder = self.reader.binder_type(closure, values).await?;
                    values = self
                        .reader
                        .with(values, self.store().variable(self.world.depth(context)));
                    context = self.world.bind(context, binder, None);
                }
                let result = self.reader.result(closure, values).await?;
                return Ok(Next::Ask(
                    vec![self.part(Property::OneValue, result, context)],
                    Then::Same,
                ));
            }
            Shape::Declared {
                global,
                instance,
                arguments,
            } => match self.stated_class(global, instance, arguments).await? {
                Some(Class::Proposition) => true,
                Some(Class::Tracked) => self.token_former(global, instance).await?,
                _ => false,
            },
            Shape::Ahead {
                global,
                instance,
                arguments,
            } => self.stated_class(global, instance, arguments).await? == Some(Class::Proposition),
            Shape::Waiting | Shape::Branches { .. } => {
                self.waiting_sort(type_, self.asked.context).await?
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
    #[waits]
    pub(super) fn one_value_of_former(
        self,
        former: Global,
        stated: Option<Class>,
    ) -> Result<Option<u64>, Wrong> {
        if stated == Some(Class::Proposition) {
            return Ok(Some(1));
        }
        let record = match self.world.source(former.source).constructors(former.member) {
            [constructor] => {
                let constructor = Global {
                    source: former.source,
                    member: *constructor,
                };
                self.reader.record_fields(constructor).await?.is_some()
            }
            _ => false,
        };
        Ok((!record).then_some(0))
    }

    /// Whether a `type` at `arguments` may have one value a term builds,
    /// before its fields: it has one constructor, no index, and is no
    /// quotient, whose one constructor is a class of values.
    #[waits]
    pub(super) fn one_value_built_of_former(
        self,
        former: Global,
        arguments: ValueList,
    ) -> Result<bool, Wrong> {
        let Some((Declaration::Former { parameters, .. }, _)) =
            self.reader.declaration(former).await?
        else {
            return Ok(false);
        };
        let source = self.world.source(former.source);
        Ok(source.constructors(former.member).len() == 1
            && self.store().list(arguments).len() == parameters as usize
            && !matches!(source.known(former.member), Some(Known::Quotient { .. })))
    }

    /// Whether a declared former is an `external` none of whose binders
    /// has the sort `tracked Type`: its values, of `tracked Type`, are
    /// tokens of one value.
    #[waits]
    fn token_former(self, global: Global, instance: Instance) -> Result<bool, Wrong> {
        if !matches!(
            self.reader.declaration(global).await?,
            Some((Declaration::External { .. }, _))
        ) {
            return Ok(false);
        }
        let declared = self.reader.declared_type(global, instance).await?;
        let Node::FunctionType { closure, .. } =
            self.store().node(self.reader.weak_head(declared).await?)
        else {
            return Ok(true);
        };
        let mut reader = self.reader;
        let mut values: &[Value] = &[];
        for _ in 0..self.reader.binders(closure) {
            let binder = reader.binder_type(closure, values).await?;
            if let Node::Sort {
                class: Some(Class::Tracked),
                ..
            } = self.store().node(reader.weak_head(binder).await?)
            {
                return Ok(false);
            }
            let (inside, variable) = reader.bound(binder);
            reader = inside;
            values = reader.with(values, variable);
        }
        Ok(true)
    }
}
