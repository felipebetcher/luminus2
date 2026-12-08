//! The rule of a call run over values: a member or a function applied to
//! values a proposer gives, each value fitted to its binder, where the
//! value and its type are what the rule answers. A goal a decider asks and
//! a value it builds a goal or a proof from are made so, so a goal of the
//! wrong type is refused where it is made, with the two types, and not
//! later where a proof that reads it is typed. This is
//! Lean's `mkAppM`, which infers each argument's type and compares it with
//! its binder, beside `mkApp`, which the rules' own rules keep
//! (`State::applied`): their values are typed by the rule that made them.
//!
//! The type of a value is read off the value (`type_of_value`), not
//! carried beside it: every value a proposer holds was made by a rule (the
//! value of a typed part, evaluation, a variable, an unknown of a type, or
//! this rule), so its type is there to be read. A form whose type is not
//! read off its head, a function or a tuple, is fitted by its parts or
//! written back and checked against the binder where nothing is counted.
//!
//! A record of values, a tuple or a constructor of a `type` at the
//! arguments of its former, is given its fields one at a time
//! (`RecordFields`): each fitted once to its binder under those before
//! it, the type of the next read off the binders left, and the record
//! made once every field has a value. A constructor with no binder has no
//! field. `tuple_at` and `constructor_fields` are its whole forms, for an
//! asker that has its fields at once.
//!
//! A goal is an `Expected`: `as_type` reads the type of a value and asks
//! that it is a sort, and a hole is made only at an `Expected` (`hole`).
//!
//! A proof a proposer writes is checked where it is solved
//! (`writer/proof.rs`, `solve_proof`), against the type of its hole, as
//! Rocq's `refine` checks the term it is given: no part of it is checked
//! twice.
//!
//! A comparison conversion leaves blocked is answered beside the value
//! (`Fitted`): the asker goes on from its pairs, and the rule calls no
//! one.
//!
//! Time: O(the values), one reading of a type and one conversion each, a
//! record's fields as any values,
//! which compares two type values by their handles first; a function
//! written back costs its term. Space: the arguments of the value made.

use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::CallsForRules;
use luminus_rules_conversion::rules_only::ConstructorsForRules;
use luminus_rules_conversion::rules_only::EqualityForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_typing::layer::HoldsTyping;
use luminus_rules_typing::rules_only::TypesForRules;
use luminus_rules_typing::rules_only::WalkForRules;
use luminus_rules_typing::rules_only::WritesForRules;
use luminus_rules_use_count::layer::HoldsCounting;
use luminus_terms::ConstructorNumber;
use luminus_terms::Target as Import;
use luminus_values::value::ValueForm;

use crate::layer::Writing;
use crate::value::Value;
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::{Differ, Refusal, Wrong};
use luminus_rules_conversion::telescope::Telescope;
use luminus_rules_typing::waiting::Fitted;
use luminus_rules_typing::writes::Waits;

/// What a value is applied to: a member of a block, mentioned where the
/// rule is asked; a value, its type read off it; a function whose type is
/// not on its head, at the type it is checked against as a value given
/// to a binder of that type is (`fitted`); or a field of a value, typed
/// through the value's type, as a function a record holds is.
#[derive(Clone, Copy, Debug)]
pub enum Callee {
    Member(Import),
    Value(Value),
    Typed(Value, Value),
    Field(Value, u32),
}

/// A value the proposer built, and its type.
type ValueTyped = (Value, Value);

/// A constructor of a `type` at its arguments: its value where every
/// field was given.
pub struct ConstructorAt {
    pub value: Option<Value>,
}

/// A value of a record given its fields one at a time, each fitted to
/// its binder under the fields before it, so each is given once: of a
/// tuple type (`tuple_fields`), or of a constructor of a `type` at the
/// arguments of its former (`constructor_fields_of`). The type of the
/// next field is read off the binders left (`next_record_field`), and the
/// record is its value once every field has one (`record_value`).
pub struct RecordFields {
    of: RecordOf,
    /// The binders of the fields, those given and those left; none for
    /// a constructor with no binder.
    telescope: Option<Telescope>,
    given: Vec<Value>,
}

impl RecordFields {
    /// The values of the fields given so far, in order.
    #[must_use]
    pub fn fields(&self) -> &[Value] {
        &self.given
    }
}

/// What a record is a value of.
enum RecordOf {
    Tuple,
    Constructor {
        former: crate::value::RigidNode,
        number: ConstructorNumber,
        constructor: crate::value::Mention,
    },
}

impl<'s> Writing<'_, 's> {
    /// The rule of a call over values: the callee applied to `values`,
    /// each fitted to its binder (`fitted`), and the type of the call.
    /// A member is mentioned at a site of its own where its block has
    /// levels, as at a mention in a term. A comparison conversion leaves
    /// blocked is answered beside, for the asker to go on from
    /// (`Fitted::answered`).
    ///
    /// # Errors
    ///
    /// `Unfitted` where a value is not of its binder's type, with both
    /// (`Refusal::Differs`); `ArgumentCount` where the values are not one
    /// for each binder.
    pub fn applied(
        &mut self,
        callee: Callee,
        values: &[Value],
    ) -> Result<Fitted<ValueTyped>, Refusal> {
        let mut waits = Vec::new();
        let call = !values.is_empty();
        let answer = self.applied_waiting(callee, (call, values), &mut waits)?;
        Ok(Fitted::new(answer, waits, true))
    }

    /// The rule of a call over values, a call even of no value: a
    /// function of no binders called, where `applied` given no value is
    /// the callee itself. A rule's lemma of no binders is proved by its
    /// call (`language/theory.md`, Rules of a goal).
    ///
    /// # Errors
    ///
    /// As `applied`, and `ArgumentCount` where the callee is no
    /// function.
    pub fn called_on(
        &mut self,
        callee: Callee,
        values: &[Value],
    ) -> Result<Fitted<ValueTyped>, Refusal> {
        let mut waits = Vec::new();
        let answer = self.applied_waiting(callee, (true, values), &mut waits)?;
        Ok(Fitted::new(answer, waits, true))
    }

    /// The callee and its type, called on `values` where `call` holds,
    /// and as it is where it does not.
    fn applied_waiting(
        &mut self,
        callee: Callee,
        (call, values): (bool, &[Value]),
        waits: &mut Waits,
    ) -> Result<(Value, Value), Refusal> {
        let (function, type_) = match callee {
            Callee::Member(target) => self.member_typed(target)?,
            Callee::Value(function) => {
                let type_ = self
                    .typing()
                    .type_of_value(function)?
                    .ok_or(Wrong::malformed())?;
                (function, type_)
            }
            Callee::Typed(function, type_) => {
                self.fitted_waiting(function, type_, waits)?;
                (function, type_)
            }
            Callee::Field(record, field) => {
                let record_type = self
                    .typing()
                    .type_of_value(record)?
                    .ok_or(Wrong::malformed())?;
                let (_, type_) = self.counting().field_type(record_type, record, field)?;
                (self.typing().field_of(record, field)?, type_)
            }
        };
        if !call {
            return Ok((function, type_));
        }
        let Some(closure) = self.converting().settled_head(type_)?.function_type() else {
            return Err(Wrong::ArgumentCount.into());
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        for value in values {
            self.given_waiting(&mut telescope, *value, waits)?;
        }
        let result = self.converting().call_result(function, &telescope)?;
        let arguments = self.converting().values(values);
        let value = self.machine.applied(self.writer, function, arguments)?;
        Ok((value, result))
    }

    /// The tuple of `fields` at a tuple type, each field fitted to its
    /// binder under the fields before it: the rule of a tuple over
    /// values, the whole form of `tuple_fields`.
    ///
    /// # Errors
    ///
    /// As `fitted`; `TupleUnexpected` where the type is no tuple type,
    /// and `FieldCount` where the fields are not one for each binder.
    pub fn tuple_at(
        &mut self,
        tuple_type: Value,
        fields: &[Value],
    ) -> Result<Fitted<Value>, Refusal> {
        let mut record = self.tuple_fields(tuple_type)?;
        let mut waits = Vec::new();
        for field in fields {
            self.field_given_waiting(&mut record, *field, &mut waits)?;
        }
        let value = self.record_value(&record)?.ok_or(Wrong::FieldCount)?;
        Ok(Fitted::new(value, waits, true))
    }

    /// The fields of a value of a tuple type, none given yet.
    ///
    /// # Errors
    ///
    /// `TupleUnexpected` where the type is no tuple type, and the unknown
    /// its head waits on.
    pub fn tuple_fields(&mut self, tuple_type: Value) -> Result<RecordFields, Refusal> {
        let Some(closure) = self.converting().settled_head(tuple_type)?.tuple_type() else {
            return Err(Wrong::TupleUnexpected.into());
        };
        Ok(RecordFields {
            of: RecordOf::Tuple,
            telescope: Some(self.converting().telescope_of(closure)?),
            given: Vec::new(),
        })
    }

    /// The fields of a value of the constructor `number` of the `type` a
    /// value of `of` is of, at the arguments of its former, none given
    /// yet; none where `of` is no `type` applied or has no such
    /// constructor. A constructor with no binder has no field.
    ///
    /// # Errors
    ///
    /// The unknown the head of `of` waits on, and the bound.
    pub fn constructor_fields_of(
        &mut self,
        of: Value,
        number: ConstructorNumber,
    ) -> Result<Option<RecordFields>, Refusal> {
        let Some(former) = self
            .converting()
            .settled_head(of)?
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        let Some(constructor) =
            self.machine
                .constructor_mention(self.writer, former.mention(), number)
        else {
            return Ok(None);
        };
        let (telescope, _) = self.converting().fields_of(former, constructor)?;
        Ok(Some(RecordFields {
            of: RecordOf::Constructor {
                former,
                number,
                constructor,
            },
            telescope,
            given: Vec::new(),
        }))
    }

    /// The type of the next field of a record, under the fields given;
    /// none where every field has its value. O(1) beside the evaluation
    /// of that type.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn next_record_field(&mut self, record: &RecordFields) -> Result<Option<Value>, Refusal> {
        match &record.telescope {
            Some(telescope) if telescope.given() < telescope.count() => {
                Ok(Some(self.converting().parameter(telescope)?))
            }
            Some(_) | None => Ok(None),
        }
    }

    /// Gives the next field of a record a value fitted to its type.
    ///
    /// # Errors
    ///
    /// As `fitted`, and `FieldCount` where every field has its value.
    pub fn give_record_field(
        &mut self,
        record: &mut RecordFields,
        value: Value,
    ) -> Result<Fitted<()>, Refusal> {
        let mut waits = Vec::new();
        self.field_given_waiting(record, value, &mut waits)?;
        Ok(Fitted::new((), waits, true))
    }

    /// `give_record_field`, with what it leaves blocked added to `waits`.
    fn field_given_waiting(
        &mut self,
        record: &mut RecordFields,
        value: Value,
        waits: &mut Waits,
    ) -> Result<(), Refusal> {
        let Some(telescope) = record
            .telescope
            .as_mut()
            .filter(|telescope| telescope.given() < telescope.count())
        else {
            return Err(Wrong::FieldCount.into());
        };
        self.given_waiting(telescope, value, waits)?;
        record.given.push(value);
        Ok(())
    }

    /// The record its fields make, once every field has its value: the
    /// tuple, or the constructor at the arguments of its former and the
    /// fields; none before. O(the fields).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn record_value(&mut self, record: &RecordFields) -> Result<Option<Value>, Refusal> {
        if self.next_record_field(record)?.is_some() {
            return Ok(None);
        }
        let value = match (&record.of, &record.telescope) {
            (RecordOf::Tuple, _) => {
                let fields = self.converting().values(&record.given);
                self.machine.values().tuple(fields)
            }
            // A constructor with no binder is its value, at no run: what
            // its former is given are its indices.
            (RecordOf::Constructor { constructor, .. }, None) => {
                let constructor = *constructor;
                self.machine
                    .member_at(self.writer, crate::value::RigidNode::new(constructor, None))?
            }
            (RecordOf::Constructor { former, number, .. }, Some(_)) => {
                let (former, number) = (*former, *number);
                let parameters = self.machine.parameters(self.writer, former.global())?;
                let given = former.given();
                let mut arguments = Vec::with_capacity(parameters as usize + record.given.len());
                for position in 0..parameters {
                    arguments.push(
                        self.machine
                            .region()
                            .argument(given, position)
                            .ok_or(Wrong::malformed())?,
                    );
                }
                arguments.extend_from_slice(&record.given);
                let arguments = self.machine.run_of(&arguments);
                self.machine
                    .constructed(self.writer, former, number, arguments)?
            }
        };
        Ok(Some(value))
    }

    /// The constructor `number` of the `type` a value of `of` is of, at
    /// its arguments, where it is one: the type of each field, given the
    /// fields before it as `fields` says, and the value of the
    /// constructor at fields. `fields` has a value for each field asked;
    /// the first field it has none for is asked with its type alone. The
    /// whole form of `constructor_fields_of`, for an asker that has its
    /// fields at once: O(the fields).
    ///
    /// # Errors
    ///
    /// As `give_record_field`, and at the bound of the check.
    pub fn constructor_fields(
        &mut self,
        of: Value,
        number: ConstructorNumber,
        fields: &[Value],
    ) -> Result<Fitted<Option<ConstructorAt>>, Refusal> {
        let Some(mut record) = self.constructor_fields_of(of, number)? else {
            return Ok(Fitted::new(None, Vec::new(), true));
        };
        let mut waits = Vec::new();
        let mut fields = fields.iter();
        while self.next_record_field(&record)?.is_some() {
            let Some(field) = fields.next() else {
                break;
            };
            self.field_given_waiting(&mut record, *field, &mut waits)?;
        }
        let value = match fields.next() {
            Some(_) => None,
            None => self.record_value(&record)?,
        };
        Ok(Fitted::new(Some(ConstructorAt { value }), waits, true))
    }

    /// Gives the next binder of a telescope a value fitted to it.
    ///
    /// # Errors
    ///
    /// As `fitted`, and `ArgumentCount` where every binder has a value.
    pub fn give_fitted(
        &mut self,
        telescope: &mut Telescope,
        value: Value,
    ) -> Result<Fitted<()>, Refusal> {
        let mut waits = Vec::new();
        self.given_waiting(telescope, value, &mut waits)?;
        Ok(Fitted::new((), waits, true))
    }

    /// `give_fitted`, with what it leaves blocked added to `waits`.
    fn given_waiting(
        &mut self,
        telescope: &mut Telescope,
        value: Value,
        waits: &mut Waits,
    ) -> Result<(), Refusal> {
        let binder = self.converting().parameter(telescope)?;
        self.fitted_waiting(value, binder, waits)?;
        Ok(self.converting().give(telescope, value)?)
    }

    // tidy(as_it_stands): a value read for a tuple or a type: every other form, an unknown among
    // them, is fitted by the rules below (`type_fitted`, `written_fitted`), which wait on it
    fn fitted_waiting(
        &mut self,
        value: Value,
        binder: Value,
        waits: &mut Waits,
    ) -> Result<(), Refusal> {
        let forced = self.converting().force(value)?;
        match forced.as_it_stands() {
            // A tuple nests as deep as its fields do: a level of the stack
            // for each.
            ValueForm::Tuple(_) => {
                return self.nested(|check| check.tuple_fitted(forced, binder, waits));
            }
            // A type fits a binder of a sort, and only one: a binder whose
            // type is not known yet waits on it.
            ValueForm::FunctionType(_) | ValueForm::TupleType(_) | ValueForm::Over(_) => {
                let settled = self.converting().settled_head(binder)?;
                return match settled.sort_parts() {
                    Some(_) => Ok(()),
                    None => self.unfitted(forced, settled.value()),
                };
            }
            ValueForm::Sort(..)
            | ValueForm::Function(_)
            | ValueForm::Rigid(_)
            | ValueForm::Constructed(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Literal(_) => {}
        }
        match self.typing().type_of_value(forced)? {
            Some(found) => self.typing().type_fitted(value, found, binder, waits),
            None => self.written_fitted(forced, binder),
        }
    }

    /// A tuple fitted to a tuple type, field by field, each under the
    /// fields before it.
    // tidy(as_it_stands): a type not known yet is checked as the rules check it (`written_fitted`),
    // which waits on it
    fn tuple_fitted(
        &mut self,
        tuple: Value,
        binder: Value,
        waits: &mut Waits,
    ) -> Result<(), Refusal> {
        // A type not known yet is checked as the rules check it, below.
        let Some(closure) = self
            .converting()
            .weak_head(binder)?
            .as_it_stands()
            .tuple_type()
        else {
            // A type of one value whose head waits, as a `match` whose
            // every branch is a tuple type: the tuple is checked as the
            // rules check it.
            return self.written_fitted(tuple, binder);
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        for field in 0..telescope.count() {
            let value = self.typing().field_of(tuple, field)?;
            self.given_waiting(&mut telescope, value, waits)?;
        }
        Ok(())
    }

    /// A value whose type is not on its head, written back where the
    /// writer stands and checked against the binder where nothing is
    /// counted, as a proof is checked where it is solved. The part is
    /// read for its verdict alone and stands nowhere: it is given up.
    fn written_fitted(&mut self, value: Value, binder: Value) -> Result<(), Refusal> {
        let term = self.typing().stated_value(value, binder, &[])?;
        let environment = self.writer.environment_now();
        self.count.enter_erased();
        let checked = self.typing().check_term(term, environment, binder);
        self.count.leave();
        match checked {
            Ok(part) => {
                self.typing().given_up(part);
                Ok(())
            }
            Err(refusal) if refusal.is_mismatch() => Err(refusal.unfitted()),
            Err(other) => Err(other),
        }
    }

    fn unfitted(&mut self, found: Value, expected: Value) -> Result<(), Refusal> {
        Err(Refusal::Differs(
            Wrong::Unfitted,
            Differ {
                found,
                expected,
                failed: None,
            },
        ))
    }

    /// A member of another block and its declared type, mentioned at a
    /// site of its own where its block has levels.
    fn member_typed(&mut self, target: Import) -> Result<(Value, Value), Refusal> {
        let site = self.typing().member_site(target)?;
        let root = self.machine.root();
        let member = self.machine.mention(self.writer, root, target, site)?;
        self.count.enter_erased();
        let type_ = self.typing().mention_type(target, site);
        self.count.leave();
        Ok((member, type_?))
    }
}
