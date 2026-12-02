//! A call of a function the checker runs, computed by a rule that compares
//! (`checked_call`), and whether a value is a value form or stops only at a
//! constant of the definition in work (`language/values.md`, Constants and
//! keys).
//!
//! Time: O(the steps of the call) within the bounds of the check. Space:
//! the values it makes.

use crate::layer::Aside;
use crate::layer::Converting;
use crate::spine::DefinitionCalled;
use crate::spine::Spine;
use crate::spine::Stepped;
use crate::value::Elimination;
use crate::value::Value;
use luminus_terms::Declaration;
use luminus_work::for_rules::WorkForRules;
use luminus_work::layer::Nesting;
use luminus_work::run::Refusal;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;

impl<'s> Converting<'s> {
    /// A call of a function the checker runs, at every argument, opened
    /// with the checker's memory (`language/values.md`, Functions the
    /// checker runs): its body, applied to the arguments, read to a value
    /// form part by part while the checker runs, so that what its body
    /// runs (an allocation, a read) is computed there and nowhere else.
    /// What waits on the call is eliminated again. None where the neutral
    /// is no such call. The value is one neutral's cell, so a check
    /// computes it once. O(the steps of the run, and the nodes of the
    /// value).
    pub(crate) fn checked_call(&mut self, spine: &Spine) -> Result<Option<Stepped>, Wrong> {
        let Some(DefinitionCalled {
            at,
            mention,
            arguments,
            ..
        }) = self.definition_called(spine)
        else {
            return Ok(None);
        };
        if !self.state().runs_in_checker(self.work(), mention) {
            return Ok(None);
        }
        let Some((_, body)) = self
            .state()
            .declaration(self.work(), mention.global())
            .and_then(Declaration::definition)
        else {
            return Ok(None);
        };
        let ran = self.in_checker(|check| {
            let function = check.evaluating(|machine, work| {
                machine.evaluate(
                    work,
                    mention.reading(),
                    body,
                    crate::value::Environment::EMPTY,
                )
            })?;
            let value = check.evaluating(|machine, work| {
                machine.eliminate_value(work, function, Elimination::Apply(arguments))
            })?;
            check.value_form(value)
        });
        Ok(Some(Stepped::given(at + 1, ran?)))
    }

    /// A value read to its weak head and each part it holds again, while
    /// the checker runs: a constructor, a tuple and a list of value
    /// forms. What stops stays as it is, for whoever reads it to say
    /// where. O(the nodes of the value), nesting with it.
    fn value_form(&mut self, value: Value) -> Result<Value, Wrong> {
        self.nested(|check| check.value_form_here(value))
    }

    fn value_form_here(&mut self, value: Value) -> Result<Value, Wrong> {
        self.state_mut().step()?;
        let value = self.weak_head(value)?;
        let parts = |check: &mut Self, given: crate::value::Arguments| {
            let mut parts = Vec::with_capacity(given.count() as usize);
            for position in 0..given.count() {
                let part = check
                    .state()
                    .region()
                    .argument(given, position)
                    .ok_or(Wrong::malformed())?;
                parts.push(check.value_form(part)?);
            }
            Ok::<_, Wrong>(check.state_mut().run_of(&parts))
        };
        if let Some(node) = value.as_it_stands().application(self.state().region()) {
            let Some(given) = node.arguments() else {
                return Ok(value);
            };
            let arguments = parts(self, given)?;
            return Ok(self.evaluating(|machine, work| {
                machine.member_at(
                    work,
                    crate::value::RigidNode::new(node.mention(), Some(arguments)),
                )
            })?);
        }
        Ok(match value {
            Value::Tuple(tuple) => {
                let fields = self.state().region()[tuple].fields();
                let fields = parts(self, fields)?;
                self.state_mut().values().tuple(fields)
            }
            // A member applied is read above.
            Value::Rigid(_)
            | Value::Constructed(_)
            | Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => value,
        })
    }

    /// Whether a binder of a type is chosen where a definition is
    /// compiled with no `constant` written: its type is a sort, or a
    /// family of types, a function type whose result is a sort
    /// (`language/values.md`, Keys). O(the binders of the family).
    pub(crate) fn chosen_at_compile_time(&mut self, type_: Value) -> Result<bool, Wrong> {
        match self.weak_head(type_)? {
            Value::Sort(..) => Ok(true),
            Value::FunctionType(_) => {
                let mut telescope = match self.telescope(type_) {
                    Ok(telescope) => telescope,
                    Err(Refusal::Stuck(_)) => return Ok(false),
                    Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
                };
                self.open_binders(&mut telescope)?;
                let result = self.result(&telescope)?;
                Ok(self
                    .weak_head(result)?
                    .as_it_stands()
                    .sort_parts()
                    .is_some())
            }
            Value::Function(_)
            | Value::Rigid(_)
            | Value::Constructed(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => Ok(false),
        }
    }

    /// Whether a function type of the closure has what is chosen at
    /// compile time: a key, or a binder whose type is a sort or a family
    /// of types. O(the binders, and those of each family).
    pub(crate) fn chooses_at_compile_time(&mut self, closure: crate::value::Closure) -> Rule<bool> {
        let mut telescope = self.telescope_of(closure)?;
        while telescope.given() < telescope.count() {
            if self.next_binder(&telescope)?.constant {
                return Ok(true);
            }
            let type_ = self.parameter(&telescope)?;
            if self.chosen_at_compile_time(type_)? {
                return Ok(true);
            }
            self.bind(&mut telescope)?;
        }
        Ok(false)
    }

    /// Whether a value names one of the variables, as written; one that
    /// waits on an unknown is not known to.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn names_any(
        &mut self,
        value: Value,
        locals: &[crate::value::Local],
    ) -> Result<bool, Wrong> {
        if locals.is_empty() {
            return Ok(false);
        }
        let mut sought = |found: crate::mentions::Met| matches!(found, crate::mentions::Met::Local(met) if locals.contains(&met));
        let mut walk = crate::mentions::Walk::new(&mut sought);
        Ok(matches!(
            self.mentions(&mut walk, value, false)?,
            crate::mentions::Mentions::Somewhere | crate::mentions::Mentions::UnderConstructors
        ))
    }
}
