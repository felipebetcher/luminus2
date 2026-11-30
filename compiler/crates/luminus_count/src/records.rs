//! The record of a field as the count reads it: the type of a field and
//! the constructor a record is read through.
//!
//! Time: O(the fields before it). Space: none.

use crate::layer::Counting;
use crate::value::RigidNode;
use crate::value::Value;
use luminus_conversion::for_rules::ConvertingForRules;
use luminus_conversion::telescope::Record;
use luminus_terms::Class;
use luminus_terms::{ConstructorNumber, Declaration};
use luminus_work::for_rules::WorkForRules;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;

impl<'s> Counting<'s> {
    /// The fields of a value of a type, read off its constructor
    /// (`language/memory.md`, Records), with the number of the
    /// constructor: those of the record (`record`), else of the
    /// constructor `value` is at its weak head, as a branch that refined
    /// it knows, else of the one constructor its type leaves by its
    /// indices and can be built (`alone`). None where nothing tells the
    /// constructor. A field is read through it, by a projection or in a
    /// cell; only a record has eta. O(1) beside `record`, and `alone`
    /// where the value tells nothing.
    ///
    /// # Errors
    ///
    /// The unknown the type or an index waits on, and the bound.
    pub(crate) fn record_by_constructor(
        &mut self,
        type_: Value,
        value: Option<Value>,
    ) -> Rule<Option<(Record, ConstructorNumber)>> {
        self.record_told(type_, Told::Value(value))
    }

    /// The fields of a value of a type by the constructor told: of the
    /// record, of the one a value is at or else the one its type leaves
    /// alone, or of the one named.
    pub(crate) fn record_told(
        &mut self,
        type_: Value,
        told: Told,
    ) -> Rule<Option<(Record, ConstructorNumber)>> {
        if let Some(record) = self.record(type_)? {
            return Ok(match told {
                Told::Constructor(number) if number != ConstructorNumber::ONLY => None,
                _ => Some((record, ConstructorNumber::ONLY)),
            });
        }
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let former = self.state().region()[rigid];
        // A class of a quotient has no field: only a `match` reads it.
        if self.values_of(former.global()).by_constructors().is_none() {
            return Ok(None);
        }
        let Some(Declaration::Former { parameters, .. }) =
            self.state().declaration(self.work(), former.global())
        else {
            return Ok(None);
        };
        let named = matches!(told, Told::Constructor(_));
        let told = match told {
            Told::Value(Some(value)) => {
                let weak = self.weak_head(value)?;
                self.evaluating(|machine, work| machine.constructor_of(work, weak))?
                    .map(|(_, number)| number)
            }
            Told::Value(None) => None,
            Told::Constructor(number) => Some(number),
        };
        let number = match told {
            Some(number) => number,
            None => match self.alone(type_)? {
                Some(number) => number,
                None => return Ok(None),
            },
        };
        let mentions = self
            .state()
            .constructor_mentions(self.work(), former.mention());
        let Some(&mention) = number.item(&mentions) else {
            // A number named past the constructors is no field.
            return match named {
                true => Ok(None),
                false => Err(Wrong::malformed().into()),
            };
        };
        let (telescope, _) = self.fields_of(former, mention)?;
        // The constructor at the parameters of the type, its indices left.
        let arguments = former.arguments().map(|given| given.first(parameters));
        Ok(Some((
            Record {
                telescope,
                parameters,
                constructor: Some(RigidNode::new(mention, arguments)),
            },
            number,
        )))
    }

    /// The mark and the type of a field of a value, under the fields
    /// before it, read off its constructor (`record_by_constructor`). O(the
    /// fields before it).
    ///
    /// # Errors
    ///
    /// `NotARecord`, `FieldCount`, and the unknown the type waits on.
    pub fn field_type(
        &mut self,
        value_type: Value,
        whole: Value,
        field: u32,
    ) -> Rule<(Option<Class>, Value)> {
        let Some((record, _)) = self.record_by_constructor(value_type, Some(whole))? else {
            let weak = self.weak_head(value_type)?;
            return Err(self.refuse(weak, Wrong::NotARecord));
        };
        let fields = record.fields();
        let (Some(mut telescope), true) = (record.telescope, field < fields) else {
            return Err(Wrong::FieldCount.into());
        };
        for before in 0..field {
            let projected =
                self.evaluating(|machine, work| machine.project(work, whole, before))?;
            self.give(&mut telescope, projected)?;
        }
        let mark = self.next_binder(&telescope)?.mark;
        Ok((mark, self.parameter(&telescope)?))
    }
}

/// What tells the constructor a record is read at
/// (`Check::record_told`).
#[derive(Clone, Copy)]
pub enum Told {
    /// A value, whose constructor at its weak head tells it, or else the
    /// one its type leaves alone; none, the one its type leaves.
    Value(Option<Value>),
    /// The constructor of that number.
    Constructor(ConstructorNumber),
}
