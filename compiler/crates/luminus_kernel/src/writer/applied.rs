//! The rule of a call run over values: a member or a function applied to
//! values a proposer gives, each value fitted to its binder, where the
//! value and its type are what the rule answers. A goal a decider asks and
//! a value it builds a goal or a proof from are made so, so a goal of the
//! wrong type is refused where it is made, with the two types, and not at
//! the definition by the kernel's walk of a proof that reads it. This is
//! Lean's `mkAppM`, which infers each argument's type and compares it with
//! its binder, beside `mkApp`, which the kernel's own rules keep
//! (`State::applied`): their values are typed by the rule that made them.
//!
//! The type of a value is read off the value (`type_of_value`), not
//! carried beside it: every value a proposer holds was made by a rule (the
//! value of a typed part, evaluation, a variable, an unknown of a type, or
//! this rule), so its type is there to be read. A form whose type is not
//! read off its head, a function or a tuple, is fitted by its parts or
//! written back and checked against the binder where nothing is counted.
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
//! Time: O(the values), one reading of a type and one conversion each,
//! which compares two type values by their handles first; a function
//! written back costs its term. Space: the arguments of the value made.

use luminus_terms::{Target as Import, Unknown};

use crate::rules::check::Check;
use crate::rules::run::Run;
use crate::rules::run::{Differ, Refusal, Wrong};
use crate::rules::typed::Expected;
use crate::rules::typing::Telescope;
use crate::rules::undecided::{Blocked, Compared, Comparison, Fitted};
use crate::rules::value::{Elimination, Head, LiteralNode, Value};

/// What a value is applied to: a member of a block, mentioned where the
/// rule is asked; a value, its type read off it; or a field of a value,
/// typed through the value's type, as a function a record holds is.
#[derive(Clone, Copy, Debug)]
pub enum Callee {
    Member(Import),
    Value(Value<Unknown>),
    Field(Value<Unknown>, u32),
}

/// A value the proposer built, and its type.
pub type ValueTyped = (Value<Unknown>, Value<Unknown>);

/// What a comparison of the proposer's application left blocked: the
/// pairs and the two types, which its asker goes on from (`Fitted`).
pub(crate) type Waits = Vec<(Blocked<Unknown>, Comparison<Unknown>)>;

impl<'s, R: Run<'s, Unknown = Unknown>> Check<'s, R> {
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
        values: &[Value<Unknown>],
    ) -> Result<Fitted<Unknown, ValueTyped>, Refusal<Unknown>> {
        let mut waits = Vec::new();
        let answer = self.applied_waiting(callee, values, &mut waits)?;
        Ok(Fitted::new(answer, waits, true))
    }

    fn applied_waiting(
        &mut self,
        callee: Callee,
        values: &[Value<Unknown>],
        waits: &mut Waits,
    ) -> Result<(Value<Unknown>, Value<Unknown>), Refusal<Unknown>> {
        let (function, type_) = match callee {
            Callee::Member(target) => self.member_typed(target)?,
            Callee::Value(function) => {
                let type_ = self.type_of_value(function)?.ok_or(Wrong::Malformed)?;
                (function, type_)
            }
            Callee::Field(record, field) => {
                let record_type = self.type_of_value(record)?.ok_or(Wrong::Malformed)?;
                let (_, type_) = self.field_type(record_type, record, field)?;
                (self.field_of(record, field)?, type_)
            }
        };
        if values.is_empty() {
            return Ok((function, type_));
        }
        let Value::FunctionType(closure) = self.weak_head(type_)? else {
            return Err(Wrong::ArgumentCount.into());
        };
        let mut telescope = self.telescope_of(closure)?;
        for value in values {
            self.given_waiting(&mut telescope, *value, waits)?;
        }
        let result = self.call_result(function, &telescope)?;
        let arguments = self.values(values);
        let value = self.state.applied(&self.work, function, arguments)?;
        Ok((value, result))
    }

    /// The tuple of `fields` at a tuple type, each field fitted to its
    /// binder under the fields before it: the rule of a tuple over
    /// values.
    ///
    /// # Errors
    ///
    /// As `fitted`; `TupleUnexpected` where the type is no tuple type,
    /// and `FieldCount` where the fields are not one for each binder.
    pub fn tuple_at(
        &mut self,
        tuple_type: Value<Unknown>,
        fields: &[Value<Unknown>],
    ) -> Result<Fitted<Unknown, Value<Unknown>>, Refusal<Unknown>> {
        let Value::TupleType(closure) = self.weak_head(tuple_type)? else {
            return Err(Wrong::TupleUnexpected.into());
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() as usize != fields.len() {
            return Err(Wrong::FieldCount.into());
        }
        let mut waits = Vec::new();
        for field in fields {
            self.given_waiting(&mut telescope, *field, &mut waits)?;
        }
        let fields = self.values(fields);
        Ok(Fitted::new(self.state.region.tuple(fields), waits, true))
    }

    /// Gives the next binder of a telescope a value fitted to it.
    ///
    /// # Errors
    ///
    /// As `fitted`, and `ArgumentCount` where every binder has a value.
    pub fn give_fitted(
        &mut self,
        telescope: &mut Telescope,
        value: Value<Unknown>,
    ) -> Result<Fitted<Unknown, ()>, Refusal<Unknown>> {
        let mut waits = Vec::new();
        self.given_waiting(telescope, value, &mut waits)?;
        Ok(Fitted::new((), waits, true))
    }

    /// `give_fitted`, with what it leaves blocked added to `waits`.
    pub(crate) fn given_waiting(
        &mut self,
        telescope: &mut Telescope,
        value: Value<Unknown>,
        waits: &mut Waits,
    ) -> Result<(), Refusal<Unknown>> {
        let binder = self.parameter(telescope)?;
        self.fitted_waiting(value, binder, waits)?;
        Ok(self.give(telescope, value)?)
    }

    /// A value that is a type, as the type a rule asks a part at: a goal.
    ///
    /// # Errors
    ///
    /// `NotAType` where the type of the value is no sort.
    pub fn as_type(
        &mut self,
        value: Value<Unknown>,
    ) -> Result<Expected<Unknown>, Refusal<Unknown>> {
        let forced = self.force(value)?;
        // A function type, a tuple type or a row is a type by its form,
        // and is not written back to be read so.
        if !matches!(
            forced,
            Value::FunctionType(_) | Value::TupleType(_) | Value::Over(_)
        ) {
            let type_ = self.type_of_value(forced)?.ok_or(Wrong::NotAType)?;
            self.is_sort(type_)?;
        }
        Ok(self.expected(value))
    }

    /// That a value is of the type `binder`: its type read off it fits,
    /// a tuple by its fields, a type of parts where a sort is asked, and a
    /// function by its term, checked against the binder where nothing is
    /// counted.
    ///
    /// # Errors
    ///
    /// `Unfitted`, the run told both types.
    pub fn fitted(
        &mut self,
        value: Value<Unknown>,
        binder: Value<Unknown>,
    ) -> Result<Fitted<Unknown, ()>, Refusal<Unknown>> {
        let mut waits = Vec::new();
        self.fitted_waiting(value, binder, &mut waits)?;
        Ok(Fitted::new((), waits, true))
    }

    fn fitted_waiting(
        &mut self,
        value: Value<Unknown>,
        binder: Value<Unknown>,
        waits: &mut Waits,
    ) -> Result<(), Refusal<Unknown>> {
        let forced = self.force(value)?;
        match forced {
            // A tuple nests as deep as its fields do: a level of the stack
            // for each.
            Value::Tuple(_) => {
                return self.nested(|check| check.tuple_fitted(forced, binder, waits));
            }
            Value::FunctionType(_) | Value::TupleType(_) | Value::Over(_) => {
                return match self.weak_head(binder)? {
                    Value::Sort(..) => Ok(()),
                    other => self.unfitted(forced, other),
                };
            }
            _ => {}
        }
        match self.type_of_value(forced)? {
            Some(found) => self.type_fitted(value, found, binder, waits),
            None => self.written_fitted(forced, binder),
        }
    }

    /// That a value is of the type `binder` where its type is read off it;
    /// a value whose type is not on its head is left to whoever walks the
    /// term it is written as (`written_back`).
    pub(crate) fn fitted_by_its_type(
        &mut self,
        value: Value<Unknown>,
        binder: Value<Unknown>,
        waits: &mut Waits,
    ) -> Result<(), Refusal<Unknown>> {
        match self.type_of_value(value)? {
            Some(found) => self.type_fitted(value, found, binder, waits),
            None => Ok(()),
        }
    }

    /// A value of a type found where a type is asked, as a part a rule
    /// takes (`Check::checked`): a type belongs to a marked sort by its
    /// class, and a comparison that meets an unknown is added to `waits`.
    fn type_fitted(
        &mut self,
        value: Value<Unknown>,
        found: Value<Unknown>,
        binder: Value<Unknown>,
        waits: &mut Waits,
    ) -> Result<(), Refusal<Unknown>> {
        match self.has_type_or_waits(found, binder, |_| Ok::<_, Refusal<Unknown>>(value)) {
            Ok(Compared::Holds) => Ok(()),
            Ok(Compared::Waits(blocked, comparison)) => {
                waits.push((blocked, comparison));
                Ok(())
            }
            Err(refusal) if refusal.is_mismatch() => Err(refusal.unfitted()),
            Err(refusal) => Err(refusal),
        }
    }

    /// A tuple fitted to a tuple type, field by field, each under the
    /// fields before it.
    fn tuple_fitted(
        &mut self,
        tuple: Value<Unknown>,
        binder: Value<Unknown>,
        waits: &mut Waits,
    ) -> Result<(), Refusal<Unknown>> {
        let Value::TupleType(closure) = self.weak_head(binder)? else {
            // A type of one value whose head waits, as a `match` whose
            // every branch is a tuple type: the tuple is checked as the
            // kernel checks it.
            return self.written_fitted(tuple, binder);
        };
        let mut telescope = self.telescope_of(closure)?;
        for field in 0..telescope.count() {
            let value = self.field_of(tuple, field)?;
            self.given_waiting(&mut telescope, value, waits)?;
        }
        Ok(())
    }

    /// A value whose type is not on its head, written back where the
    /// writer stands and checked against the binder where nothing is
    /// counted, as a proof is checked where it is solved.
    fn written_fitted(
        &mut self,
        value: Value<Unknown>,
        binder: Value<Unknown>,
    ) -> Result<(), Refusal<Unknown>> {
        let term = self.stated_value(value, binder, &[])?;
        let environment = self.work.environment_now();
        let held = self.hold_body();
        self.enter_erased();
        let checked = self.check(term, environment, binder);
        self.leave();
        self.body_awaited_again(held);
        match checked {
            Ok(_) => Ok(()),
            Err(refusal) if refusal.is_mismatch() => Err(refusal.unfitted()),
            Err(other) => Err(other),
        }
    }

    fn unfitted(
        &mut self,
        found: Value<Unknown>,
        expected: Value<Unknown>,
    ) -> Result<(), Refusal<Unknown>> {
        Err(Refusal::Differs(
            Wrong::Unfitted,
            Differ { found, expected },
        ))
    }

    /// The type of a value, read off its head: a variable's, a neutral's
    /// and what a declared member gives (`type_of_waiting`), a member or
    /// a constructor at its arguments, an unknown's, a literal's and a
    /// sort's. None for a form whose type is not on its head: a function,
    /// a tuple, a function type, a tuple type. O(the arguments of the
    /// head).
    ///
    /// # Errors
    ///
    /// What reading the declared type refuses.
    pub fn type_of_value(
        &mut self,
        value: Value<Unknown>,
    ) -> Result<Option<Value<Unknown>>, Refusal<Unknown>> {
        // A mention of a definition is read before it is forced, which
        // opens it to its body: a function, whose type is not on its head.
        if let Some(type_) = self.type_of_waiting(value)? {
            return Ok(Some(type_));
        }
        let forced = self.force(value)?;
        if let Some(type_) = self.type_of_waiting(forced)? {
            return Ok(Some(type_));
        }
        Ok(match forced {
            Value::Sort(_, level) => Some(Value::Sort(None, self.state.region.raised(level, 1)?)),
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                let declared = self.state.declared_type(&self.work, node.mention)?;
                match node.arguments {
                    None => Some(declared),
                    Some(given) => {
                        let Value::FunctionType(closure) = self.weak_head(declared)? else {
                            return Err(Wrong::Malformed.into());
                        };
                        let mut telescope = self.telescope_of(closure)?;
                        for position in 0..given.count {
                            let argument = self
                                .state
                                .region
                                .value(given.start + position)
                                .ok_or(Wrong::Malformed)?;
                            self.give(&mut telescope, argument)?;
                        }
                        Some(self.call_result(Value::Rigid(rigid), &telescope)?)
                    }
                }
            }
            Value::Unknown(flexible) => {
                let unknown = self.state.region.flexibles[flexible.0].unknown;
                self.entries.type_of(unknown)
            }
            // An unknown applied to values: the result of its type, a
            // function type, at them.
            Value::Neutral(neutral) => {
                let node = self.state.region.neutrals[neutral.0];
                let (Head::Unknown(flexible), None, Some(Elimination::Apply(given))) =
                    (node.head, node.of, node.elimination)
                else {
                    return Ok(None);
                };
                let unknown = self.state.region.flexibles[flexible.0].unknown;
                let Some(type_) = self.entries.type_of(unknown) else {
                    return Ok(None);
                };
                let Value::FunctionType(closure) = self.weak_head(type_)? else {
                    return Ok(None);
                };
                let mut telescope = self.telescope_of(closure)?;
                for position in 0..given.count {
                    let argument = self
                        .state
                        .region
                        .value(given.start + position)
                        .ok_or(Wrong::Malformed)?;
                    self.give(&mut telescope, argument)?;
                }
                Some(self.result(&telescope)?)
            }
            Value::Literal(literal) => Some(match self.state.region.literals[literal.0] {
                LiteralNode::Natural { of, .. }
                | LiteralNode::Offset { of, .. }
                | LiteralNode::List { of, .. } => Value::Rigid(of),
                LiteralNode::Word { of, .. } => of,
            }),
            // A function, a tuple, a function type or a tuple type: its
            // type is not on its head. A function is checked against a
            // type, never inferred (`fitted`).
            _ => None,
        })
    }

    /// A member of another block and its declared type, mentioned at a
    /// site of its own where its block has levels.
    fn member_typed(
        &mut self,
        target: Import,
    ) -> Result<(Value<Unknown>, Value<Unknown>), Refusal<Unknown>> {
        let site = self.member_site(target)?;
        let root = self.state.root;
        let member = self.state.mention(&self.work, root, target, site)?;
        self.enter_erased();
        let type_ = self.mention_type(target, site);
        self.leave();
        Ok((member, type_?))
    }
}
