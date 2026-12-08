//! The constructors of a `type` as conversion and the walk read them: the
//! fields of a constructor at its arguments, the one a type leaves by its
//! indices, whether a constructor fits by the unification of indices, and
//! whether a `type` needs a tag, how its constructors lie in memory at
//! its arguments (`constructors_laid`), the one decision the layout and
//! the judgments that read memory take; and the refinement in force.
//!
//! Time: O(the fields) for the fields; O(the constructors squared) for
//! whether a type needs a tag, once for each former; O(the constructors)
//! for how they lie in memory. Space: the answer of each former.

use crate::comparison::unify::Equation;
use crate::comparison::unify::Fit;
use crate::layer::{Converting, Refined};
use crate::rules_only::BuiltForRules;
use crate::rules_only::ReadingsForRules;
use crate::rules_only::RefiningForRules;
use crate::rules_only::TelescopeForRules;
use crate::types::built::Built;
use crate::types::telescope::Telescope;
use crate::value::Environment;
use crate::value::Global;
use crate::value::Local;
use crate::value::Mention;
use crate::value::Refinement;
use crate::value::RigidNode;
use crate::value::Value;
use luminus_rules_block_in_work::run::Refusal;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_block_in_work::run::refusal;
use luminus_terms::Class;
use luminus_terms::{ConstructorNumber, Declaration};
use luminus_values::value::ValueForm;

impl<'s> Converting<'_, 's> {
    /// The constructor of a `type` that a value of a type is of, where it
    /// is told by the type alone: the one it has where it can be built,
    /// or the one of several that fits by the unification of its indices
    /// and can be built (rule 5 of Rules, `built.rs`). None for any other type. Nothing
    /// stays defined. O(the constructors), each one unification and the
    /// walk of its fields.
    ///
    /// # Errors
    ///
    /// The unknown the type, an index or a field waits on.
    pub fn alone(&mut self, type_: Value) -> Result<Option<ConstructorNumber>, Refusal> {
        let Some(former) = self
            .settled_head(type_)?
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        if !self
            .machine
            .declaration(self.writer, former.global())
            .and_then(Declaration::former)
            .is_some()
        {
            return Ok(None);
        }
        let constructors = self
            .machine
            .constructor_mentions(self.writer, former.mention());
        if let [constructor] = constructors[..] {
            let only = ConstructorNumber::ONLY;
            let built = self.constructor_built(former, only, constructor)?;
            return Ok((built != crate::types::built::Built::Never).then_some(only));
        }
        Ok(self.fitting_alone(former, type_)?.map(|(number, _)| number))
    }

    /// The constructor of a `type` with no tag that a value of a type is
    /// of: the one that can be built and fits its arguments, with no
    /// equation left open (`fitting_alone`; `language/proofs.md`,
    /// `Valid`, The hole). None for any other.
    ///
    /// # Errors
    ///
    /// The unknown the type, an index or a field waits on.
    pub fn fitted_alone(&mut self, type_: Value) -> Result<Option<ConstructorNumber>, Refusal> {
        let Some(former) = self
            .settled_head(type_)?
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        Ok(match self.fitting_alone(former, type_)? {
            Some((number, true)) => Some(number),
            Some((_, false)) | None => None,
        })
    }

    /// The one constructor of several that can be built (rule 5,
    /// `built.rs`) and fits a type by the unification of its indices
    /// (`fit`, as coverage asks it), and whether its fit left no equation
    /// open. None where none fits or several do. Nothing stays defined.
    /// O(the constructors), each one unification and the walk of its
    /// fields.
    ///
    /// # Errors
    ///
    /// The unknown the type, an index or a field waits on.
    pub(crate) fn fitting_alone(
        &mut self,
        former: RigidNode,
        type_: Value,
    ) -> Result<Option<(ConstructorNumber, bool)>, Refusal> {
        let constructors = self
            .machine
            .constructor_mentions(self.writer, former.mention());
        let mut alone = None;
        for (number, constructor) in ConstructorNumber::each(constructors.len()).zip(constructors) {
            if self.constructor_built(former, number, constructor)?
                == crate::types::built::Built::Never
            {
                continue;
            }
            // What the constructor's fit puts in force ends with it.
            let fits = luminus_structures::setting::with(self, Refined::ByTheWalk, |check| {
                let scrutinee = check.machine.values().local(type_);
                check.fit::<Refusal>(
                    former,
                    constructor,
                    type_,
                    scrutinee.into(),
                    Environment::EMPTY,
                )
            });
            if let Some(fitted) = fits? {
                if alone.is_some() {
                    return Ok(None);
                }
                alone = Some((number, fitted.typed));
            }
        }
        Ok(alone)
    }

    /// The refinement in force, the innermost: what the branches around
    /// what is checked now learned. What is kept to be taken up later
    /// keeps it, as the rules made it, and the one function of the rules
    /// that takes it up stands under it again (`refined_as`).
    #[must_use]
    pub fn refinement(&self) -> Option<Refinement> {
        self.machine.region().refined()
    }
}

/// A constructor over variables for its fields.
pub struct Constructed {
    pub value: Value,
    /// The type the constructor gives there.
    pub type_: Value,
    /// The fields inside the environment given.
    pub inside: Environment,
    /// The variables, each with the mark of its field.
    pub fields: Vec<(Local, Option<Class>)>,
}

/// A constructor that fits the type of a scrutinee.
pub struct Fitted {
    pub constructed: Constructed,
    /// The equations left, in order.
    pub left: Vec<Equation>,
    /// The variables the unification defined, which are in force.
    pub defined: Vec<(crate::value::Local, Value)>,
    /// Whether the constructor is known to have the type of the
    /// scrutinee: no equation of their indices is left.
    pub typed: bool,
}

impl Fitted {
    /// The equations its unification left, in order.
    pub fn left(&self) -> &[Equation] {
        &self.left
    }
}

/// How the constructors of a `type` lie in memory at its arguments
/// (`Converting::constructors_laid`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ConstructorsLaid {
    /// None can be built: a record of no field.
    Empty,
    /// One is laid out alone, as its record with no tag: the one
    /// constructor of the `type`, or the one of several that can be
    /// built, by its place.
    Alone(usize),
    /// Several can be built, which the indices tell apart at each
    /// instance: each record at offset 0, with no tag; whether each can
    /// be built, by its place.
    Untagged(Vec<bool>),
    /// Several can be built that may meet: a tag, in the tag shape or the
    /// niche shape.
    Tagged,
}

/// How a constructor whose building waits on a variable is read where
/// the constructors of a `type` are laid out.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Waiting {
    /// It leaves the decision waiting.
    Waits,
    /// It may be built, as wherever the type is used: a judgment over
    /// every instance reads it so.
    MayBeBuilt,
}

/// What of `constructors.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait ConstructorsForRules<'s> {
    /// The equations of the indices of a `type` applied, the type of a
    /// scrutinee, with those of the type a constructor gives: each at the
    /// type its index has under the indices before it, on its own side.
    fn index_equations(
        &mut self,
        former: RigidNode,
        constructed_type: Value,
    ) -> Rule<Vec<Equation>>;
    /// Whether a `type` needs a tag: two of its constructors may meet
    /// (`language/proofs.md`, No size). A `type` with no index needs one
    /// where it has two constructors. With indices, the types two
    /// constructors give are unified with the parameters and the fields
    /// of both as variables, and an equation left counts as meeting.
    ///
    /// Time: O(1) with no index; otherwise one unification for each pair
    /// of constructors until a pair meets, so O(constructors squared)
    /// for a family whose constructors never meet. A table of the
    /// constructors by the head of their first index would ask only the
    /// pairs that share one. Kept for each former of a check.
    fn needs_tag(&mut self, former: Global) -> Result<bool, Refusal>;
    /// The binders of a constructor of a `type` applied, the parameters
    /// of the type given: its fields are those left. None for a
    /// constructor with no binder. `FieldCount` where the former is given
    /// fewer arguments than it has parameters or one does not fit; a
    /// fault where the declared type is no function type, which the rule
    /// of a constructor refused.
    fn fields_of(
        &mut self,
        former: RigidNode,
        constructor: Mention,
    ) -> Result<(Option<Telescope>, Value), Wrong>;
    /// A constructor of the type of a scrutinee over new variables for
    /// its fields, inside an environment.
    fn constructed(
        &mut self,
        former: RigidNode,
        constructor: Mention,
        environment: Environment,
    ) -> Result<Constructed, Wrong>;
    /// Whether a constructor fits the type of a scrutinee. None where it
    /// does not; otherwise what its branch is checked with, the variables
    /// defined being in force.
    fn fit<E: From<Refusal>>(
        &mut self,
        former: RigidNode,
        constructor: Mention,
        scrutinee_type: Value,
        scrutinee: Value,
        environment: Environment,
    ) -> Result<Option<Fitted>, E>;
    /// How the constructors of a `type` lie in memory at its arguments
    /// (`language/compilation.md`, Layout): the one decision the layout
    /// lays a `type` out by, and the judgments that read what a value
    /// holds in memory read it by (`judgment.rs`, `NoSize`, `Plain`), so no
    /// judgment says of a shape what its layout does not. None where it
    /// waits on a variable, read as `waiting` says. O(the constructors),
    /// each asked whether it can be built (`built.rs`), and whether the
    /// type needs a tag, kept for each former (`needs_tag`).
    ///
    /// # Errors
    ///
    /// The unknown what it reads waits on, and the bound.
    fn constructors_laid(
        &mut self,
        node: RigidNode,
        waiting: Waiting,
    ) -> Result<Option<ConstructorsLaid>, Refusal>;
}

impl<'s> ConstructorsForRules<'s> for Converting<'_, 's> {
    fn index_equations(
        &mut self,
        former: RigidNode,
        constructed_type: Value,
    ) -> Rule<Vec<Equation>> {
        let parameters = self.machine.parameters(self.writer, former.global())?;
        let given = former.given();
        if given.count() == parameters {
            return Ok(Vec::new());
        }
        let Some(other) = self
            .settled_head(constructed_type)?
            .member_applied(self.machine.region())
        else {
            return Err(Wrong::ConstructorResult.into());
        };
        let other = other.given();
        if other.count() != given.count() {
            return Err(Wrong::ConstructorResult.into());
        }
        let declared = self.machine.declared_type(self.writer, former.mention())?;
        let Some(closure) = self.settled_head(declared)?.function_type() else {
            return Err(Wrong::FormerType.into());
        };
        let (mut left_types, mut right_types) =
            (self.telescope_of(closure)?, self.telescope_of(closure)?);
        let mut equations = Vec::with_capacity((given.count() - parameters) as usize);
        for position in 0..given.count() {
            let left = self.machine.region().argument(given, position);
            let right = self.machine.region().argument(other, position);
            let (left, right) = (
                left.ok_or(Wrong::malformed())?,
                right.ok_or(Wrong::malformed())?,
            );
            if position >= parameters {
                equations.push(Equation {
                    left,
                    right,
                    left_type: self.parameter(&left_types)?,
                    right_type: self.parameter(&right_types)?,
                });
            }
            self.give(&mut left_types, left)?;
            self.give(&mut right_types, right)?;
        }
        Ok(equations)
    }

    fn needs_tag(&mut self, former: Global) -> Result<bool, Refusal> {
        if self.machine.constructors(self.writer, former).len() < 2 {
            return Ok(false);
        }
        let key = (former.source(), former.member());
        if self.work.limits().tuning.shortcuts.kept
            && let Some(kept) = self.kept_answer::<crate::memos::Tags>(key)
        {
            return Ok(self.machine.values().answer(kept));
        }
        let start = self.reading_starts();
        let mention = self.machine.by_rule(former)?;
        let parameters = self.machine.parameters(self.writer, former)?;
        let declared = self.machine.declared_type(self.writer, mention)?;
        let indexed = match self.settled_head(declared)?.function_type() {
            Some(closure) => {
                let mut telescope = self.telescope_of(closure)?;
                let indexed = telescope.count() > parameters;
                for _ in 0..parameters {
                    self.bind(&mut telescope)?;
                }
                indexed.then(|| self.given(&telescope))
            }
            None => None,
        };
        let Some(arguments) = indexed else {
            let reads = self.reads_since(start);
            self.kept
                .memos_mut()
                .keep_answer::<crate::memos::Tags>(key, true, reads);
            return Ok(true);
        };
        let node = RigidNode::new(mention, Some(arguments));
        let constructors = self.machine.constructor_mentions(self.writer, mention);
        let mut meet = false;
        'pairs: for (number, &one) in constructors.iter().enumerate() {
            for &other in &constructors[number + 1..] {
                // What the unification of the two puts in force ends with it.
                let pair = Refined::ByTheWalk;
                let fit = luminus_structures::setting::with(self, pair, |check| -> Rule<Fit> {
                    let one = check.constructed(node, one, Environment::EMPTY)?;
                    let other = check.constructed(node, other, Environment::EMPTY)?;
                    let Some(left) = check
                        .settled_head(one.type_)?
                        .member_applied(check.machine.region())
                    else {
                        return Err(Wrong::ConstructorResult.into());
                    };
                    let left = node.at(left.arguments());
                    let equations = check.index_equations(left, other.type_)?;
                    check.unify_indices(equations, |_, _, _| {})
                })?;
                if let Fit::Fits { .. } = fit {
                    meet = true;
                    break 'pairs;
                }
            }
        }
        let reads = self.reads_since(start);
        self.kept
            .memos_mut()
            .keep_answer::<crate::memos::Tags>(key, meet, reads);
        Ok(meet)
    }

    fn fields_of(
        &mut self,
        former: RigidNode,
        constructor: Mention,
    ) -> Result<(Option<Telescope>, Value), Wrong> {
        let parameters = self.machine.parameters(self.writer, former.global())?;
        let given = former.given();
        if given.count() < parameters {
            return Err(Wrong::FieldCount);
        }
        let declared = self.machine.declared_type(self.writer, constructor)?;
        let telescope = match self.weak_head(declared)?.as_it_stands_or_fault()? {
            ValueForm::FunctionType(closure) => {
                let mut telescope = self.telescope_of(closure)?;
                for position in 0..parameters {
                    let value = self.machine.region().argument(given, position);
                    self.give(&mut telescope, value.ok_or(Wrong::malformed())?)
                        .map_err(|_| Wrong::FieldCount)?;
                }
                Some(telescope)
            }
            _ if parameters == 0 => None,
            // The rule of a constructor refused any other type where the
            // former has parameters: an unknown here is a fault.
            ValueForm::Sort(..)
            | ValueForm::Function(_)
            | ValueForm::Rigid(_)
            | ValueForm::Constructed(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => return Err(Wrong::malformed()),
        };
        Ok((telescope, declared))
    }

    fn constructed(
        &mut self,
        former: RigidNode,
        constructor: Mention,
        environment: Environment,
    ) -> Result<Constructed, Wrong> {
        let parameters = self.machine.parameters(self.writer, former.global())?;
        let of_type = former.given();
        let (mut telescope, declared) = self.fields_of(former, constructor)?;
        let fields = telescope
            .as_ref()
            .map_or(0, |telescope| telescope.count() - parameters);
        let given = self
            .machine
            .values()
            .reserve((parameters + fields) as usize);
        let frame = self.machine.values().frame_over(
            environment,
            given.skipping(parameters).ok_or(Wrong::malformed())?,
        );
        let inside = Environment::of(environment, frame, fields);
        let mut bound = Vec::with_capacity(fields as usize);
        for position in 0..given.count() {
            let value = if position < parameters {
                let value = self.machine.region().argument(of_type, position);
                value.ok_or(Wrong::malformed())?
            } else {
                let Some(telescope) = &mut telescope else {
                    return Err(Wrong::malformed());
                };
                let mark = self.next_binder(telescope)?.mark;
                let variable = self.bind(telescope)?;
                bound.push((variable, mark));
                variable.into()
            };
            self.machine.values().give(given, position, value);
        }
        let type_ = match &telescope {
            Some(telescope) => self.result(telescope)?,
            None => declared,
        };
        let value = self.machine.member_at(
            self.writer,
            RigidNode::new(constructor, (given.count() > 0).then_some(given)),
        )?;
        Ok(Constructed {
            value,
            type_,
            inside,
            fields: bound,
        })
    }

    fn fit<E: From<Refusal>>(
        &mut self,
        former: RigidNode,
        constructor: Mention,
        scrutinee_type: Value,
        scrutinee: Value,
        environment: Environment,
    ) -> Result<Option<Fitted>, E> {
        let before = self.machine.region().refined();
        let constructed = self
            .constructed(former, constructor, environment)
            .map_err(refusal)?;
        let indices = self
            .index_equations(former, constructed.type_)
            .map_err(E::from)?;
        let mut defined = Vec::new();
        let Fit::Fits { mut left } =
            self.unify_indices(indices, |_, local, value| defined.push((local, value)))?
        else {
            return Ok(None);
        };
        // Where the indices are one, the constructor has the type of the
        // scrutinee, and the two are compared; where an equation of them
        // is left, the two are of two types.
        let typed = left.is_empty();
        if typed {
            let whole = vec![Equation {
                left: scrutinee,
                right: constructed.value,
                left_type: scrutinee_type,
                right_type: constructed.type_,
            }];
            match self.unify_indices(whole, |_, local, value| defined.push((local, value))) {
                Ok(Fit::Fits { left: of_value }) => left = of_value,
                Ok(Fit::Never) => {
                    self.refine_to(before);
                    return Ok(None);
                }
                Err(refusal) => {
                    self.refine_to(before);
                    return Err(refusal.into());
                }
            }
        }
        Ok(Some(Fitted {
            constructed,
            left,
            defined,
            typed,
        }))
    }

    fn constructors_laid(
        &mut self,
        node: RigidNode,
        waiting: Waiting,
    ) -> Result<Option<ConstructorsLaid>, Refusal> {
        let count = self
            .machine
            .constructor_mentions(self.writer, node.mention())
            .len();
        match count {
            0 => return Ok(Some(ConstructorsLaid::Empty)),
            1 => return Ok(Some(ConstructorsLaid::Alone(0))),
            _ => {}
        }
        let built = self.constructors_built(node)?;
        let counted = |which: Built| built.iter().filter(|&&each| each == which).count();
        let (yes, waits) = match waiting {
            Waiting::MayBeBuilt => (counted(Built::Yes) + counted(Built::Waits), 0),
            Waiting::Waits => (counted(Built::Yes), counted(Built::Waits)),
        };
        Ok(match (yes, waits) {
            (0, 0) => Some(ConstructorsLaid::Empty),
            (1, 0) => {
                let alone = built.iter().position(|&each| each != Built::Never);
                Some(ConstructorsLaid::Alone(alone.ok_or(Wrong::malformed())?))
            }
            (2.., _) => match self.needs_tag(node.global())? {
                true => Some(ConstructorsLaid::Tagged),
                false => Some(ConstructorsLaid::Untagged(
                    built.iter().map(|&each| each != Built::Never).collect(),
                )),
            },
            _ => None,
        })
    }
}
