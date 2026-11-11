//! The names the rules know (`language/theory.md`, Conversion and
//! equality): `Unit`, `Empty`, `Equal`, `Equivalent`, `Quotient` and
//! `Objective`, and `Computes`, which is a definition.
//!
//! A block states which of its members are these (`luminus_terms`,
//! `Known`). Nothing is taken on trust: `stated_known` checks that the
//! member has the shape its rule reads, so the rule is sound for any
//! member stated, whatever its name and wherever it is declared. A rule
//! that produces another of them, as a row of `Equal` gives `Empty`,
//! reaches it through what the member states, so no table of the run
//! holds them.
//!
//! Time: O(the binders and the constructors of the member) to check a
//! shape, once for each block; O(1) to ask what a member is.

use luminus_terms::{Class, Declaration, Known, Member, Read, Target};

use crate::check::Check;
use crate::run::{Part, Refusal, Run, Wrong};
use crate::value::{Global, Instance, RigidNode, Value};

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The known name a member is stated to be. O(1).
    pub(crate) fn known_name(&self, global: Global) -> Option<Known> {
        match self.state.block_of(global) {
            None => self.run.root().known(global.member),
            Some(block) => block.known(global.member),
        }
    }

    /// Whether a type is the `Unit` the rules know: what a function with
    /// no `->` gives, and the type of a block with no value where
    /// nothing is expected of it (`language/syntax.md`, Functions,
    /// Blocks). O(1) past the head of the type.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, and the bound of the check.
    pub fn is_the_unit(&mut self, type_: Value<R::Unknown>) -> Result<bool, Refusal<R::Unknown>> {
        match self.weak_head(type_)? {
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                Ok(self.known_name(node.global) == Some(Known::Unit))
            }
            other => match self.state.flexible(other) {
                Some(unknown) => Err(Refusal::Stuck(unknown)),
                None => Ok(false),
            },
        }
    }

    /// The name the rules know that the former at the head of a type is
    /// stated to be; none for any other type. O(1) past the head.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn known_head(&mut self, type_: Value<R::Unknown>) -> Result<Option<Known>, Wrong> {
        Ok(match self.weak_head(type_)? {
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                self.known_name(node.global)
            }
            _ => None,
        })
    }

    /// Whether a member is stated to be `known`, companions aside.
    pub(crate) fn is_known(&self, global: Global, known: fn(Known) -> bool) -> bool {
        self.known_name(global).is_some_and(known)
    }

    /// The member a known name names beside itself: `target` is written
    /// in the block of `of`.
    pub(crate) fn companion(&mut self, of: Global, target: Target) -> Result<Global, Wrong> {
        match target {
            Target::Own(member) => Ok(Global {
                source: of.source,
                member,
            }),
            Target::Imported(_) => {
                let root = self.state.root;
                let instance = self.state.instance_of(&self.run, of, root, None)?;
                Ok(self.state.resolve(&self.run, instance, target))
            }
        }
    }

    /// A known former alone, as a value: the mention of it by a rule,
    /// read where `at` reads.
    pub(crate) fn known_value(&mut self, global: Global, at: Instance) -> Value<R::Unknown> {
        self.state.region.rigid(RigidNode {
            global,
            at,
            site: None,
            arguments: None,
        })
    }

    /// Checks that a member of the block in work has the shape of the
    /// known name it is stated to be; a member that states none stands.
    ///
    /// # Errors
    ///
    /// `KnownShape` where the shape is another, and what the rules
    /// refuse.
    pub fn stated_known(&mut self, member: Member) -> Rule<'s, (), R> {
        let Some(known) = self.run.root().known(member) else {
            return Ok(());
        };
        let root = self.state.root;
        let global = self.state.resolve(&self.run, root, Target::Own(member));
        let holds = self.levels_aside(|check| check.known_holds(global, known))?;
        if holds {
            Ok(())
        } else {
            Err(Wrong::KnownShape.into())
        }
    }

    fn known_holds(&mut self, global: Global, known: Known) -> Rule<'s, bool, R> {
        Ok(match known {
            Known::Unit => self.is_unit(global)?,
            Known::Empty => self.is_empty(global)?,
            Known::Equal { unit, empty } => {
                let unit = self.companion(global, unit)?;
                let empty = self.companion(global, empty)?;
                self.is_known(unit, |known| known == Known::Unit)
                    && self.is_known(empty, |known| known == Known::Empty)
                    && self.is_equal(global)?
            }
            Known::Equivalent => self.is_equivalent(global)?,
            Known::Quotient { equivalent } => {
                let equivalent = self.companion(global, equivalent)?;
                self.is_known(equivalent, |known| known == Known::Equivalent)
                    && self.is_quotient(global, equivalent)?
            }
            Known::Objective => self.is_objective(global)?,
            Known::Computes { equal } => {
                let equal = self.companion(global, equal)?;
                self.is_known(equal, |known| matches!(known, Known::Equal { .. }))
                    && self.is_computes(global, equal)?
            }
        })
    }

    #[expect(
        clippy::type_complexity,
        reason = "the parts of a shape, read in place"
    )]
    fn former_type(&mut self, global: Global) -> Rule<'s, Option<(Value<R::Unknown>, u32)>, R> {
        let Some(Declaration::Former { parameters, .. }) =
            self.state.declaration(&self.run, global, Part::Kind)
        else {
            return Ok(None);
        };
        let root = self.state.root;
        let type_ = self.state.declared_type(&self.run, global, root, None)?;
        Ok(Some((type_, parameters)))
    }

    fn is_proposition_sort(&mut self, type_: Value<R::Unknown>) -> Result<bool, Wrong> {
        Ok(matches!(
            self.weak_head(type_)?,
            Value::Sort(Some(Class::Proposition), _)
        ))
    }

    fn is_bare_sort(&mut self, type_: Value<R::Unknown>) -> Result<bool, Wrong> {
        Ok(matches!(self.weak_head(type_)?, Value::Sort(None, _)))
    }

    fn constructor_types(&mut self, former: Global) -> Rule<'s, Vec<Value<R::Unknown>>, R> {
        let root = self.state.root;
        let mut types = Vec::new();
        for member in self.state.constructors(&self.run, former) {
            let constructor = Global {
                source: former.source,
                member,
            };
            types.push(
                self.state
                    .declared_type(&self.run, constructor, root, None)?,
            );
        }
        Ok(types)
    }

    fn is_unit(&mut self, global: Global) -> Rule<'s, bool, R> {
        let Some((type_, 0)) = self.former_type(global)? else {
            return Ok(false);
        };
        if !self.is_proposition_sort(type_)? {
            return Ok(false);
        }
        let [constructor] = self.constructor_types(global)?[..] else {
            return Ok(false);
        };
        Ok(matches!(self.weak_head(constructor)?, Value::Rigid(_)))
    }

    fn is_empty(&mut self, global: Global) -> Rule<'s, bool, R> {
        let Some((type_, 0)) = self.former_type(global)? else {
            return Ok(false);
        };
        Ok(self.is_proposition_sort(type_)? && self.constructor_types(global)?.is_empty())
    }

    /// A definition of three binders whose result is a sort of
    /// propositions and whose body, at the three, is `equal` at them:
    /// so a proof of it is a proof that its last two arguments are
    /// equal, which is what a rule of computation reads
    /// (`computation.rs`).
    fn is_computes(&mut self, global: Global, equal: Global) -> Rule<'s, bool, R> {
        let Some(Declaration::Definition { body, .. }) =
            self.state.declaration(&self.run, global, Part::Body)
        else {
            return Ok(false);
        };
        let root = self.state.root;
        let type_ = self.state.declared_type(&self.run, global, root, None)?;
        let Some((_, variables, result)) = self.opened_binders(type_, 3)? else {
            return Ok(false);
        };
        if !self.is_proposition_sort(result)? {
            return Ok(false);
        }
        let function = self.evaluate(body, crate::value::Environment::EMPTY)?;
        if !matches!(function, Value::Function(_)) {
            return Ok(false);
        }
        let given = self.state.region.reserve(variables.len());
        for (position, variable) in variables.iter().enumerate() {
            self.state
                .region
                .give(given.start + position as u32, *variable);
        }
        let at = self.state.applied(&self.run, function, given)?;
        Ok(self.is_at(at, equal, &variables)?)
    }

    /// Opens a function type of exactly `count` binders, answering the
    /// type of each binder under the variables before it, the variables,
    /// and the result. None where the type is no such function type.
    #[expect(
        clippy::type_complexity,
        reason = "the parts of a shape, read in place"
    )]
    fn opened_binders(
        &mut self,
        type_: Value<R::Unknown>,
        count: u32,
    ) -> Rule<
        's,
        Option<(
            Vec<Value<R::Unknown>>,
            Vec<Value<R::Unknown>>,
            Value<R::Unknown>,
        )>,
        R,
    > {
        if !matches!(self.weak_head(type_)?, Value::FunctionType(_)) {
            return Ok(None);
        }
        let mut telescope = self.telescope(type_)?;
        if telescope.count() != count {
            return Ok(None);
        }
        let (mut types, mut variables) = (Vec::new(), Vec::new());
        for _ in 0..count {
            types.push(self.parameter(&telescope)?);
            variables.push(self.bind(&mut telescope)?);
        }
        let result = self.result(&telescope)?;
        Ok(Some((types, variables, result)))
    }

    fn same(&mut self, left: Value<R::Unknown>, right: Value<R::Unknown>) -> Result<bool, Wrong> {
        self.converts_as_it_stands(left, right)
    }

    /// Whether a type is `former` at exactly these arguments.
    fn is_at(
        &mut self,
        type_: Value<R::Unknown>,
        former: Global,
        arguments: &[Value<R::Unknown>],
    ) -> Result<bool, Wrong> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(false);
        };
        let rigid = self.state.region.rigids[rigid.0];
        let given = rigid.arguments.unwrap_or(crate::value::Arguments::NONE);
        if !self.state.same_global(rigid.global, former) || given.count() != arguments.len() {
            return Ok(false);
        }
        for (position, argument) in arguments.iter().enumerate() {
            let found = self.state.region.value(given.start + position as u32);
            if !self.same(found.ok_or(Wrong::Malformed)?, *argument)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `(T: Type, left: T, right: T) -> proposition Type` with two
    /// parameters, and one constructor at `(T, left, left)`.
    fn is_equal(&mut self, global: Global) -> Rule<'s, bool, R> {
        let Some((type_, 2)) = self.former_type(global)? else {
            return Ok(false);
        };
        let Some((types, variables, result)) = self.opened_binders(type_, 3)? else {
            return Ok(false);
        };
        if !(self.is_bare_sort(types[0])?
            && self.same(types[1], variables[0])?
            && self.same(types[2], variables[0])?
            && self.is_proposition_sort(result)?)
        {
            return Ok(false);
        }
        let [constructor] = self.constructor_types(global)?[..] else {
            return Ok(false);
        };
        let Some((_, own, result)) = self.opened_binders(constructor, 2)? else {
            return Ok(false);
        };
        Ok(self.is_at(result, global, &[own[0], own[1], own[1]])?)
    }

    /// Whether a type is `function (a: T, b: T) -> proposition Type`.
    fn is_relation(
        &mut self,
        type_: Value<R::Unknown>,
        of: Value<R::Unknown>,
    ) -> Rule<'s, bool, R> {
        let Some((types, _, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        Ok(self.same(types[0], of)?
            && self.same(types[1], of)?
            && self.is_proposition_sort(result)?)
    }

    /// `(T: Type, Related: relation on T, objective: _, a: T, b: T) ->
    /// proposition Type` with three parameters, and the four constructors
    /// of the least equivalence: a step of `Related`, the same value, a
    /// step back, and two steps through a value.
    fn is_equivalent(&mut self, global: Global) -> Rule<'s, bool, R> {
        let Some((type_, 3)) = self.former_type(global)? else {
            return Ok(false);
        };
        let Some((types, variables, result)) = self.opened_binders(type_, 5)? else {
            return Ok(false);
        };
        if !(self.is_bare_sort(types[0])?
            && self.is_relation(types[1], variables[0])?
            && self.same(types[3], variables[0])?
            && self.same(types[4], variables[0])?
            && self.is_proposition_sort(result)?)
        {
            return Ok(false);
        }
        let [step, same, back, through] = self.constructor_types(global)?[..] else {
            return Ok(false);
        };
        // Each constructor: how many fields of `T` come first, then the
        // pairs each proof field is at, then the pair of the result. A
        // proof field of the first constructor is of `Related`, and of
        // the others of the type itself.
        #[expect(
            clippy::type_complexity,
            reason = "the parts of a shape, read in place"
        )]
        let shapes: [(
            Value<R::Unknown>,
            u32,
            &[(usize, usize)],
            (usize, usize),
            bool,
        ); 4] = [
            (step, 2, &[(0, 1)], (0, 1), true),
            (same, 1, &[], (0, 0), false),
            (back, 2, &[(1, 0)], (0, 1), false),
            (through, 3, &[(0, 1), (1, 2)], (0, 2), false),
        ];
        for (constructor, values, proofs, at, related) in shapes {
            let count = 3 + values + proofs.len() as u32;
            let Some((types, own, result)) = self.opened_binders(constructor, count)? else {
                return Ok(false);
            };
            let parameters = [own[0], own[1], own[2]];
            let field = |position: usize| own[3 + position];
            for value in 0..values as usize {
                if !self.same(types[3 + value], own[0])? {
                    return Ok(false);
                }
            }
            for (proof, &(left, right)) in proofs.iter().enumerate() {
                let type_ = types[3 + values as usize + proof];
                let holds = if related {
                    let given = self.state.region.reserve(2);
                    self.state.region.give(given.start, field(left));
                    self.state.region.give(given.start + 1, field(right));
                    let applied = self.state.applied(&self.run, own[1], given)?;
                    self.same(type_, applied)?
                } else {
                    let arguments = [
                        parameters[0],
                        parameters[1],
                        parameters[2],
                        field(left),
                        field(right),
                    ];
                    self.is_at(type_, global, &arguments)?
                };
                if !holds {
                    return Ok(false);
                }
            }
            let arguments = [
                parameters[0],
                parameters[1],
                parameters[2],
                field(at.0),
                field(at.1),
            ];
            if !self.is_at(result, global, &arguments)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `(T: Type, Related: relation on T, objective: _) -> Type` with
    /// three parameters and one constructor of one field of `T`, whose
    /// `objective` is of the type `equivalent` asks.
    fn is_quotient(&mut self, global: Global, equivalent: Global) -> Rule<'s, bool, R> {
        let Some((type_, 3)) = self.former_type(global)? else {
            return Ok(false);
        };
        let Some((types, variables, result)) = self.opened_binders(type_, 3)? else {
            return Ok(false);
        };
        if !(self.is_bare_sort(types[0])?
            && self.is_relation(types[1], variables[0])?
            && matches!(self.weak_head(result)?, Value::Sort(..)))
        {
            return Ok(false);
        }
        // The `objective` of the two formers is of one type, since a row
        // of `Equal` hands the one to the other.
        let root = self.state.root;
        let of_equivalent = self
            .state
            .declared_type(&self.run, equivalent, root, None)?;
        let mut telescope = self.telescope(of_equivalent)?;
        self.give(&mut telescope, variables[0])?;
        self.give(&mut telescope, variables[1])?;
        let asked = self.parameter(&telescope)?;
        if !self.same(types[2], asked)? {
            return Ok(false);
        }
        let [constructor] = self.constructor_types(global)?[..] else {
            return Ok(false);
        };
        let Some((types, own, result)) = self.opened_binders(constructor, 4)? else {
            return Ok(false);
        };
        Ok(
            self.same(types[3], own[0])?
                && self.is_at(result, global, &[own[0], own[1], own[2]])?,
        )
    }

    /// A declared former of one type.
    fn is_objective(&mut self, global: Global) -> Rule<'s, bool, R> {
        if !matches!(
            self.state.declaration(&self.run, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let root = self.state.root;
        let type_ = self.state.declared_type(&self.run, global, root, None)?;
        let Some((types, _, result)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        Ok(matches!(self.weak_head(types[0])?, Value::Sort(..))
            && matches!(self.weak_head(result)?, Value::Sort(..)))
    }
}
