//! A call of a function the checker runs, computed by a rule that compares
//! (`checked_call`), and whether a value is a value form or stops only at a
//! constant of the definition in work (`language/values.md`, Constants and
//! keys).
//!
//! Time: O(the steps of the call) within the bounds of the check. Space:
//! the values it makes.

use crate::layer::Aside;
use crate::layer::Converting;
use crate::reduction::spine::DefinitionCalled;
use crate::reduction::spine::Spine;
use crate::reduction::spine::Stepped;
use crate::rules_only::MentionsForRules;
use crate::rules_only::TelescopeForRules;
use crate::value::Elimination;
use crate::value::Value;
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::Refusal;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::Wrong;
use luminus_terms::Declaration;
use luminus_values::value::ValueForm;

/// How the checker computes the argument of a binder at a call that is
/// compiled (`Check::computed_argument`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ComputedArgument {
    /// Not: the program holds it.
    Held,
    /// To a value form that mentions no variable of the program: a key,
    /// and an argument of a function the checker runs.
    Closed,
    /// To a type, up to the variables of the program it mentions, which
    /// are erased in it: the argument of a `Type` binder or of a binder
    /// of a family of types. Two that differ only in them are one
    /// instance, and where the layout reads one the type has none.
    UpToVariables,
}

/// What a call that builds a value builds it with: a constructor, whose
/// arguments after the parameters of its type are its fields, or a
/// former; a tuple is built as a constructor of no parameter.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Builds {
    Constructor { parameters: u32 },
    Former,
}

impl ComputedArgument {
    /// Whether the checker computes it at all.
    #[must_use]
    pub fn computed(self) -> bool {
        match self {
            Self::Held => false,
            Self::Closed | Self::UpToVariables => true,
        }
    }
}

impl<'s> Converting<'_, 's> {
    /// A call of a function the checker runs, at every argument, opened
    /// with the checker's memory (`language/values.md`, Functions the
    /// checker runs): its body, applied to the arguments, read to a value
    /// form part by part while the checker runs, so that what its body
    /// runs (an allocation, a read) is computed there and nowhere else.
    /// What waits on the call is eliminated again. None where the neutral
    /// is no such call. The value is one neutral's cell, so a check
    /// computes it once. O(the steps of the run, and the nodes of the
    /// value).
    pub(super) fn checked_call(&mut self, spine: &Spine) -> Result<Option<Stepped>, Wrong> {
        let Some(DefinitionCalled {
            at,
            mention,
            arguments,
            ..
        }) = self.definition_called(spine)
        else {
            return Ok(None);
        };
        if !self.machine.runs_in_checker(self.writer, mention) {
            return Ok(None);
        }
        let Some((_, body)) = self
            .machine
            .declaration(self.writer, mention.global())
            .and_then(Declaration::definition)
        else {
            return Ok(None);
        };
        let ran = self.in_checker(|check| {
            let function = check.machine.evaluate(
                check.writer,
                mention.reading(),
                body,
                crate::value::Environment::EMPTY,
            )?;
            let value = check.machine.eliminate_value(
                check.writer,
                function,
                Elimination::Apply(arguments),
            )?;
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
        self.machine.step()?;
        let value = self.weak_head(value)?;
        let parts = |check: &mut Self, given: crate::value::Arguments| {
            let mut parts = Vec::with_capacity(given.count() as usize);
            for position in 0..given.count() {
                let part = check
                    .machine
                    .region()
                    .argument(given, position)
                    .ok_or(Wrong::malformed())?;
                parts.push(check.value_form(part)?);
            }
            Ok::<_, Wrong>(check.machine.run_of(&parts))
        };
        if let Some(node) = value
            .as_it_stands_or_fault()?
            .application(self.machine.region())
        {
            let Some(given) = node.arguments() else {
                return Ok(value);
            };
            let arguments = parts(self, given)?;
            return Ok(self.machine.member_at(
                self.writer,
                crate::value::RigidNode::new(node.mention(), Some(arguments)),
            )?);
        }
        // A member applied is read above; any other value but a tuple
        // stays as it is.
        Ok(match value.as_it_stands_or_fault()?.tuple() {
            Some(tuple) => {
                let fields = self.machine.region()[tuple].fields();
                let fields = parts(self, fields)?;
                self.machine.values().tuple(fields)
            }
            None => value,
        })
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
        let mut sought = |found: crate::types::mentions::Met| matches!(found, crate::types::mentions::Met::Local(met) if locals.contains(&met));
        let mut walk = crate::types::mentions::Walk::new(&mut sought);
        Ok(matches!(
            self.mentions(&mut walk, value, false)?,
            crate::types::mentions::Mentions::Somewhere
                | crate::types::mentions::Mentions::UnderConstructors
        ))
    }
}

/// What of `checked.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait CheckedForRules<'s> {
    /// Whether a binder of a type is chosen where a definition is
    /// compiled with no `constant` written: its type is a sort, or a
    /// family of types, a function type whose result is a sort
    /// (`language/values.md`, Keys). O(the binders of the family).
    fn chosen_at_compile_time(&mut self, type_: Value) -> Result<bool, Wrong>;
    /// How the argument of a binder at a call that is compiled is a value
    /// the checker computes (`language/values.md`, Keys, and Functions the
    /// checker runs): a key, written `constant` or chosen at compile time,
    /// and each argument in the program of a function the checker runs.
    /// The argument of a binder chosen at compile time, a `Type` binder or
    /// a binder of a family of types, is a type, computed up to the
    /// variables of the program it mentions, which are erased in it; any
    /// other is computed closed. `kind` is the callee's. A parameter of the
    /// former of a constructor is no such argument: it is given where
    /// nothing runs (`constructor_parameters`). The one reading of it: the
    /// rule of a call, the copy a call demands, the cycles of instance
    /// binders and the walk of a copy ask it. O(the binders of the family
    /// of the type).
    fn computed_argument(
        &mut self,
        kind: Option<luminus_terms::Kind>,
        binder: &luminus_terms::Binder,
        type_: Value,
    ) -> Result<ComputedArgument, Wrong>;
    /// How many first binders of a callee are the parameters of the
    /// former of the constructor it names: a value of a constructor holds
    /// its fields and no parameter, so a parameter is given where nothing
    /// runs. None where the member is no constructor. O(1).
    fn constructor_parameters(
        &mut self,
        member: crate::value::Global,
    ) -> Result<Option<u32>, Wrong>;
    /// What a call of the member builds a value with: a constructor or a
    /// former, whose application is no call; none for any other member.
    /// O(1).
    fn builds(&mut self, member: crate::value::Global) -> Result<Option<Builds>, Wrong>;
    /// Whether a function type of the closure has what is chosen at
    /// compile time: a key, or a binder whose type is a sort or a family
    /// of types. O(the binders, and those of each family).
    fn chooses_at_compile_time(&mut self, closure: crate::value::Closure) -> Rule<bool>;
}

impl<'s> CheckedForRules<'s> for Converting<'_, 's> {
    // tidy(as_it_stands): whether a binder's type is a sort or a family of types, read where a
    // binder is entered or the replay reads a finished statement: a type not known yet is not
    // chosen (a finding: the rule of a binder could wait)
    fn chosen_at_compile_time(&mut self, type_: Value) -> Result<bool, Wrong> {
        match self.weak_head(type_)?.as_it_stands() {
            ValueForm::Sort(..) => Ok(true),
            ValueForm::FunctionType(_) => {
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
            ValueForm::Function(_)
            | ValueForm::Rigid(_)
            | ValueForm::Constructed(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => Ok(false),
        }
    }

    fn computed_argument(
        &mut self,
        kind: Option<luminus_terms::Kind>,
        binder: &luminus_terms::Binder,
        type_: Value,
    ) -> Result<ComputedArgument, Wrong> {
        if self.chosen_at_compile_time(type_)? {
            return Ok(ComputedArgument::UpToVariables);
        }
        let checked = kind == Some(luminus_terms::Kind::Checked)
            && !matches!(
                binder.mark,
                Some(luminus_terms::Class::Ghost | luminus_terms::Class::Tracked)
            );
        Ok(match binder.constant || checked {
            true => ComputedArgument::Closed,
            false => ComputedArgument::Held,
        })
    }

    fn constructor_parameters(
        &mut self,
        member: crate::value::Global,
    ) -> Result<Option<u32>, Wrong> {
        let Some(former) = self.machine.former_of(self.writer, member) else {
            return Ok(None);
        };
        Ok(Some(self.machine.parameters(self.writer, former)?))
    }

    fn builds(&mut self, member: crate::value::Global) -> Result<Option<Builds>, Wrong> {
        if let Some(parameters) = self.constructor_parameters(member)? {
            return Ok(Some(Builds::Constructor { parameters }));
        }
        Ok(match self.machine.declaration(self.writer, member) {
            Some(Declaration::Former { .. }) => Some(Builds::Former),
            _ => None,
        })
    }

    fn chooses_at_compile_time(&mut self, closure: crate::value::Closure) -> Rule<bool> {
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
}
