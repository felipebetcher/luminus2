//! The constructors of a `type` as conversion and the walk read them: the
//! fields of a constructor at its arguments, the one a type leaves by its
//! indices, whether a constructor fits by the unification of indices, and
//! whether a `type` needs a tag; and the refinement in force.
//!
//! Time: O(the fields) for the fields; O(the constructors squared) for
//! whether a type needs a tag, once for each former. Space: the answer of
//! each former.

use crate::layer::{Converting, Refined};
use crate::telescope::Telescope;
use crate::unify::Equation;
use crate::unify::Fit;
use crate::value::Environment;
use crate::value::Global;
use crate::value::Local;
use crate::value::Mention;
use crate::value::Refinement;
use crate::value::RigidNode;
use crate::value::Value;
use luminus_terms::Class;
use luminus_terms::{ConstructorNumber, Declaration};
use luminus_work::run::Refusal;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;
use luminus_work::run::refusal;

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
            .declaration(&*self.writer, former.global())
            .and_then(Declaration::former)
            .is_some()
        {
            return Ok(None);
        }
        let constructors = self
            .machine
            .constructor_mentions(&*self.writer, former.mention());
        if let [constructor] = constructors[..] {
            let only = ConstructorNumber::ONLY;
            let built = self.constructor_built(former, only, constructor)?;
            return Ok((built != crate::built::Built::Never).then_some(only));
        }
        let mut alone = None;
        for (number, constructor) in ConstructorNumber::each(constructors.len()).zip(constructors) {
            if self.constructor_built(former, number, constructor)? == crate::built::Built::Never {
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
            if fits?.is_some() {
                if alone.is_some() {
                    return Ok(None);
                }
                alone = Some(number);
            }
        }
        Ok(alone)
    }

    /// Whether a constructor fits the type of a scrutinee. None where it
    /// does not; otherwise what its branch is checked with, the variables
    /// defined being in force.
    pub(crate) fn fit<E: From<Refusal>>(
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

    /// The equations of the indices of a `type` applied, the type of a
    /// scrutinee, with those of the type a constructor gives: each at the
    /// type its index has under the indices before it, on its own side.
    pub(crate) fn index_equations(
        &mut self,
        former: RigidNode,
        constructed_type: Value,
    ) -> Rule<Vec<Equation>> {
        let parameters = self.machine.parameters(&*self.writer, former.global())?;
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
        let declared =
            self.evaluating(|machine, work| machine.declared_type(work, former.mention()))?;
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
    pub(crate) fn needs_tag(&mut self, former: Global) -> Result<bool, Refusal> {
        if self.machine.constructors(&*self.writer, former).len() < 2 {
            return Ok(false);
        }
        let key = (former.source(), former.member());
        if self.ledger.limits().tuning.shortcuts.kept
            && let Some(known) = self.kept.conversion_memos.tags.get(&key)
        {
            return Ok(*known);
        }
        let mention = self.machine.by_rule(former)?;
        let parameters = self.machine.parameters(&*self.writer, former)?;
        let declared = self.evaluating(|machine, work| machine.declared_type(work, mention))?;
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
            self.kept.conversion_memos.tags.insert(key, true);
            return Ok(true);
        };
        let node = RigidNode::new(mention, Some(arguments));
        let constructors = self.machine.constructor_mentions(&*self.writer, mention);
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
        self.kept.conversion_memos.tags.insert(key, meet);
        Ok(meet)
    }

    /// The binders of a constructor of a `type` applied, the parameters
    /// of the type given: its fields are those left. None for a
    /// constructor with no binder.
    pub(crate) fn fields_of(
        &mut self,
        former: RigidNode,
        constructor: Mention,
    ) -> Result<(Option<Telescope>, Value), Wrong> {
        let parameters = self.machine.parameters(&*self.writer, former.global())?;
        let given = former.given();
        if given.count() < parameters {
            return Err(Wrong::FieldCount);
        }
        let declared = self.evaluating(|machine, work| machine.declared_type(work, constructor))?;
        let telescope = match self.weak_head(declared)? {
            Value::FunctionType(closure) => {
                let mut telescope = self.telescope_of(closure)?;
                for position in 0..parameters {
                    let value = self.machine.region().argument(given, position);
                    self.give(&mut telescope, value.ok_or(Wrong::malformed())?)
                        .map_err(|_| Wrong::FieldCount)?;
                }
                Some(telescope)
            }
            _ if parameters == 0 => None,
            Value::Sort(..)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Constructed(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => return Err(Wrong::FieldCount),
        };
        Ok((telescope, declared))
    }

    /// A constructor of the type of a scrutinee over new variables for
    /// its fields, inside an environment.
    pub(crate) fn constructed(
        &mut self,
        former: RigidNode,
        constructor: Mention,
        environment: Environment,
    ) -> Result<Constructed, Wrong> {
        let parameters = self.machine.parameters(&*self.writer, former.global())?;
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
        let value = self.evaluating(|machine, work| {
            machine.member_at(
                work,
                RigidNode::new(constructor, (given.count() > 0).then_some(given)),
            )
        })?;
        Ok(Constructed {
            value,
            type_,
            inside,
            fields: bound,
        })
    }

    /// The refinement in force, the innermost: what the branches around
    /// what is checked now learned. What is kept to be taken up later
    /// keeps it, as the rules made it, and the one function of the rules
    /// that takes it up stands under it again (`refined_as`).
    #[must_use]
    pub fn refinement(&self) -> Option<Refinement> {
        self.machine.region().refined()
    }

    /// Whether what was learned under a refinement still holds: it is
    /// among those in force, or is none. O(the refinements in force).
    #[must_use]
    pub fn in_force(&self, refinement: Option<Refinement>) -> bool {
        self.machine.region().in_force(refinement)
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

/// The rules of this module, as the layers above reach them: each lends
/// the view and runs the rule of the same name on it. O(1) beside it.
impl<'s> crate::layer::ConversionLayer<'s> {
    #[inline]
    pub fn alone(&mut self, type_: Value) -> Result<Option<ConstructorNumber>, Refusal> {
        self.view().alone(type_)
    }

    #[inline]
    #[must_use]
    pub fn refinement(&mut self) -> Option<Refinement> {
        self.view().refinement()
    }

    #[inline]
    #[must_use]
    pub fn in_force(&mut self, refinement: Option<Refinement>) -> bool {
        self.view().in_force(refinement)
    }
}
