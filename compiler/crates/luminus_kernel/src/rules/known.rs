//! The names the rules know (`language/theory.md`, Conversion and
//! equality): `Unit`, `Empty`, `Equal`, `Equivalent`, `Quotient`,
//! the formers of the judgments read off a type (`Known::Judged`), and
//! `Computes`, which is a definition, as `NoSize` and `Plain` are. A declared former the judgments read otherwise than by
//! its class is stated with how (`Known::Former`): its declaration is
//! the trust boundary, and the statement is checked for shape alone.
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

use crate::rules::enumerations::IntegerForm;
use std::sync::Arc;

use luminus_terms::{
    Block, Class, Declaration, Instruction, Judgment, Known, Member, Memory, NumberOf, Operation,
    Read, Stating, Table, Target, Term,
};

use crate::rules::check::Check;
use crate::rules::class::Held;
use crate::rules::layout_node::{LayoutField, LayoutNode, ScalarKind};

/// A known name applied: the name, and its arguments.
pub type KnownApplied = (Known, Vec<Value>);

/// A member a rule reads in a role: the mention the block in work states
/// it read, or, where a frozen block states none and its absence would
/// skip a check, the member the scope answers, mentioned at no site.
enum ReadInRole<'s> {
    Stated(Term),
    Scope(&'s Arc<Block>, Member),
}

/// What a rule does that asks a member in a role and reads none.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Absent {
    /// It computes or proves less with none, so it only refuses more.
    RefusesMore,
    /// It holds a check only where a member answers, and skips it with
    /// none, so it would accept more: the kernel reads the member the
    /// scope answers whatever the block states (`stated_read`).
    SkipsACheck,
}

/// What a rule does that asks a member in the role `stating` and reads
/// none. A role a rule asks for is added here, with no rest, so it does
/// not compile until it says.
#[must_use]
pub(crate) fn absent(stating: Stating) -> Absent {
    match stating {
        // What lays a type out: with none, a binder that runs is not
        // asked for a layout (`replay/compiled.rs`).
        Stating::Layout => Absent::SkipsACheck,
        // A lemma of a rule that is not stated is no rule in force; an
        // instance that is not, a former without the property; the rest,
        // a value or a fact not computed.
        Stating::Rule
        | Stating::Instance(_)
        | Stating::View
        | Stating::NaturalOf
        | Stating::IntegerOf
        | Stating::FromBits
        | Stating::RepWord(_)
        | Stating::Fraction
        | Stating::Law(_)
        | Stating::Packing { .. }
        | Stating::Replicate => Absent::RefusesMore,
    }
}

/// The mention a frozen block states it read beside its terms, by the
/// role a rule asks for and the member that role names
/// (`Known::stating`), the lemma of a rule naming itself: the mention,
/// and the member it mentions.
pub(crate) type StatedReads = luminus_structures::Map<
    (Stating, Option<crate::rules::rules_in_force::Symbol>),
    (Term, crate::rules::rules_in_force::Symbol),
>;
use crate::rules::run::{Part, Refusal, Wrong};
use crate::rules::value::{
    Arguments, Environment, Global, Head, Instance, NeutralNode, RigidNode, Value,
};

type Rule<T> = Result<T, Refusal>;

/// A member the block in work states it read, and its mention evaluated
/// (`Check::stated_mention`).
type StatedMention = (Global, Value);

/// The premises of an instance at a former's arguments, in order.
pub(crate) type Premises = Vec<Premise>;

/// A premise of an instance of a judgment at its arguments: a judgment at
/// a type, which the walk asks there, or any other proposition, a fact
/// whoever runs the walk holds (`judgment.rs`, `FactAsked`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum Premise {
    Judged(Judgment, Value),
    Fact(Value),
}

impl<'s> Check<'s> {
    /// The known name a member is stated to be. O(1).
    pub(crate) fn known_name(&self, global: Global) -> Option<Known> {
        self.state.known(&self.work, global)
    }

    /// Whether a type is the `Unit` the rules know: what a function with
    /// no `->` gives, and the type of a block with no value where
    /// nothing is expected of it (`language/syntax.md`, Functions,
    /// Blocks). O(1) past the head of the type.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, and the bound of the check.
    pub fn is_the_unit(&mut self, type_: Value) -> Result<bool, Refusal> {
        match self.weak_head(type_)? {
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                Ok(self.known_name(node.global()) == Some(Known::Unit))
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
    pub fn known_head(&mut self, type_: Value) -> Result<Option<Known>, Wrong> {
        Ok(match self.weak_head(type_)? {
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                self.known_name(node.global())
            }
            _ => None,
        })
    }

    /// Whether a member is an instance of `judgment` at `former`
    /// (`Known::Instance`): its type is
    /// `function (x1: A1, ..., xn: An, p1: J1(X1), ...) -> J(F(x1, ..., xn))`,
    /// the binders of the former in order, each of the type the former
    /// states and given to it as itself, then premises, each a judgment at a type or a proposition, a fact
    /// whoever runs the walk holds. So the walk applies it to
    /// the arguments of the former as they stand, with no unification and
    /// no search (`judgment.rs`, `instance_premises`). An instance at
    /// chosen arguments would beside the reading by the former be
    /// incoherent, as Rust found of an `impl Send` at chosen arguments
    /// (`suspicious_auto_trait_impls`, rust-lang/rust#93367): what depends
    /// on an argument is a premise, which the model's lemma states and the
    /// walk asks.
    ///
    /// The instance of `Splits` is the former's instance of `Fractional`
    /// (`language/proofs.md`, `Splits`): its binders are the former's but
    /// its part, the first of the known `Part`, and it gives
    /// `Fractional(function (part) { F(x1, ..., part, ..., xn) })`, the
    /// former abstracted at its part, as Iris's `Fractional Φ` is of a
    /// predicate with its other arguments fixed (`bi/lib/fractional.v`).
    /// O(the binders).
    fn is_instance(&mut self, global: Global, judgment: Judgment, former: Global) -> Rule<bool> {
        let declared = self.state.type_by_rule(&self.work, former)?;
        let arity = match self.weak_head(declared)? {
            Value::FunctionType(_) => self.telescope(declared)?.count(),
            _ => 0,
        };
        let part = match judgment {
            Judgment::Splits => match self.part_binder(declared)? {
                Some((position, of)) => Some((position, of)),
                None => return Ok(false),
            },
            _ => None,
        };
        // The instance's own binders: the former's, but its part.
        let own = arity - u32::from(part.is_some());
        let mut type_ = self.state.type_by_rule(&self.work, global)?;
        // The value each binder of the former is given: the instance's
        // binder, or at the part the variable the family is applied to.
        let mut given = Vec::with_capacity(arity as usize);
        // A judgment defined as a function type, as `Plain`, is the
        // result, and none of its binders is the instance's.
        if self.judgment_goal(type_)?.is_none()
            && let Value::FunctionType(_) = self.weak_head(type_)?
        {
            let mut telescope = self.telescope(type_)?;
            // The former's binders, given the instance's: each binder of
            // the instance is of the type of the former's, so it is applied
            // at every argument the former takes and at no narrower one.
            let mut binders = match arity {
                0 => None,
                _ => Some(self.telescope(declared)?),
            };
            let mut taken = 0;
            while telescope.given() < telescope.count() {
                if let (Some((at, of)), Some(binders)) = (part, &mut binders)
                    && given.len() == at as usize
                {
                    let variable = self.new_variable(of);
                    self.give(binders, variable)?;
                    given.push(variable);
                    continue;
                }
                let ours = self.parameter(&telescope)?;
                if taken >= own {
                    if self.judgment_goal(ours)?.is_none() && !self.class_of(ours)?.proposition {
                        return Ok(false);
                    }
                } else if let Some(binders) = &binders {
                    let theirs = self.parameter(binders)?;
                    if !self.converts_levels_aside(ours, theirs)? {
                        return Ok(false);
                    }
                }
                let local = self.bind(&mut telescope)?;
                if taken < own {
                    given.push(local);
                    if let Some(binders) = &mut binders {
                        self.give(binders, local)?;
                    }
                }
                taken += 1;
            }
            type_ = self.result(&telescope)?;
        }
        // A part last among the binders comes after the instance's.
        if let Some((at, of)) = part
            && given.len() == at as usize
        {
            given.push(self.new_variable(of));
        }
        if given.len() != arity as usize {
            return Ok(false);
        }
        let at_former = match part {
            Some((at, _)) => match self.fractional_family(type_)? {
                Some(family) => self.applied_to(family, &[given[at as usize]])?,
                None => return Ok(false),
            },
            None => {
                let Some((of, at_former)) = self.judgment_goal(type_)? else {
                    return Ok(false);
                };
                if of != judgment {
                    return Ok(false);
                }
                at_former
            }
        };
        let Value::Rigid(head) = self.weak_head(at_former)? else {
            return Ok(false);
        };
        let node = self.state.region.rigids[head.0];
        let head = node.global();
        let same_block = match (self.state.block_of(head), self.state.block_of(former)) {
            (Some(one), Some(other)) => Arc::ptr_eq(one, other),
            (None, None) => true,
            _ => false,
        };
        if !same_block || head.member != former.member {
            return Ok(false);
        }
        let arguments = node
            .arguments
            .unwrap_or(crate::rules::value::Arguments::NONE);
        if arguments.count() != arity as usize {
            return Ok(false);
        }
        for (position, parameter) in given.into_iter().enumerate() {
            let argument = self.argument_at(arguments, position)?;
            let (Value::Local(given), Value::Local(bound)) = (self.weak_head(argument)?, parameter)
            else {
                return Ok(false);
            };
            if given != bound {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The place of the part of a former, and its type: its first binder
    /// of the known `Part`, which the search reads as the part of a token
    /// too. O(the binders).
    ///
    /// # Errors
    ///
    /// The bound of the check.
    pub(crate) fn part_binder(&mut self, declared: Value) -> Rule<Option<(u32, Value)>> {
        if !matches!(self.weak_head(declared)?, Value::FunctionType(_)) {
            return Ok(None);
        }
        let mut telescope = self.telescope(declared)?;
        while telescope.given() < telescope.count() {
            let binder = self.parameter(&telescope)?;
            if self.known_head(binder)? == Some(Known::Part) {
                return Ok(Some((telescope.given(), binder)));
            }
            self.bind(&mut telescope)?;
        }
        Ok(None)
    }

    /// The family of a type `Fractional(family)`, where its head is stated
    /// `Known::Fractional`. O(1) past its weak head.
    fn fractional_family(&mut self, type_: Value) -> Result<Option<Value>, Wrong> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let node = self.state.region.rigids[rigid.0];
        if self.known_name(node.global()) != Some(Known::Fractional) {
            return Ok(None);
        }
        let arguments = node
            .arguments
            .unwrap_or(crate::rules::value::Arguments::NONE);
        if arguments.count() != 1 {
            return Ok(None);
        }
        Ok(Some(self.argument_at(arguments, 0)?))
    }

    /// The family of a type `Divisible(family)`, where its head is stated
    /// `Known::Divisible`. O(1) past its weak head.
    pub(crate) fn divisible_family(&mut self, type_: Value) -> Result<Option<Value>, Wrong> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let node = self.state.region.rigids[rigid.0];
        if self.known_name(node.global()) != Some(Known::Divisible) {
            return Ok(None);
        }
        let arguments = node
            .arguments
            .unwrap_or(crate::rules::value::Arguments::NONE);
        if arguments.count() != 1 {
            return Ok(None);
        }
        Ok(Some(self.argument_at(arguments, 0)?))
    }

    /// The family of a type `Shelled(family)`, where its head is stated
    /// `Known::Shelled`. O(1) past its weak head.
    ///
    /// # Errors
    ///
    /// The bound of the check.
    pub fn shelled_family(&mut self, type_: Value) -> Result<Option<Value>, Wrong> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let node = self.state.region.rigids[rigid.0];
        if self.known_name(node.global()) != Some(Known::Shelled) {
            return Ok(None);
        }
        let arguments = node
            .arguments
            .unwrap_or(crate::rules::value::Arguments::NONE);
        if arguments.count() != 1 {
            return Ok(None);
        }
        Ok(Some(self.argument_at(arguments, 0)?))
    }

    /// Whether a member is `Fractional(Token)`: a `type` of one parameter,
    /// a family of tokens over one binder of the known `Part`. What its
    /// fields are, `split` and `join`, its role's type says where it is
    /// declared (`luminus_elaborator`, `roles.rs`). O(1).
    fn is_fractional(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 1)) = self.former_type(global)? else {
            return Ok(false);
        };
        let Some((types, _, _)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        let Some((binders, _, result)) = self.opened_binders(types[0], 1)? else {
            return Ok(false);
        };
        Ok(self.known_head(binders[0])? == Some(Known::Part)
            && matches!(
                self.weak_head(result)?,
                Value::Sort(Some(Class::Tracked), _)
            ))
    }

    /// Whether a member is `Divisible(Token)`: a `type` of one parameter,
    /// a family of tokens over a type, a `Pointer` of it and the known
    /// `Part`, which the cut through an instance reads (`cells.rs`). O(1).
    fn is_divisible(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 1)) = self.former_type(global)? else {
            return Ok(false);
        };
        let Some((types, _, _)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        let Some((binders, _, result)) = self.opened_binders(types[0], 3)? else {
            return Ok(false);
        };
        Ok(matches!(self.weak_head(binders[0])?, Value::Sort(..))
            && matches!(
                self.known_head(binders[1])?,
                Some(Known::Former {
                    memory: Some(luminus_terms::Memory::Pointer),
                    ..
                })
            )
            && self.known_head(binders[2])? == Some(Known::Part)
            && matches!(
                self.weak_head(result)?,
                Value::Sort(Some(Class::Tracked), _)
            ))
    }

    /// Whether a member is `Shelled(Token)`: a `type` of one parameter,
    /// a family of tokens over a cell's type, an address, a content and a
    /// part (`is_family_type`). O(1).
    fn is_shelled(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 1)) = self.former_type(global)? else {
            return Ok(false);
        };
        let Some((types, _, _)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        self.is_family_type(types[0])
    }

    /// Whether a type is that of the family of a shell, `function (T:
    /// Type, at: Pointer(T), content: Content(T), part: Part) -> tracked
    /// Type`: the last binder of `Shell` and the parameter of `Shelled`.
    /// O(its binders).
    fn is_family_type(&mut self, type_: Value) -> Rule<bool> {
        let Some((binders, own, result)) = self.opened_binders(type_, 4)? else {
            return Ok(false);
        };
        let at = matches!(
            self.known_applied(binders[1])?,
            Some((Known::Former { memory: Some(luminus_terms::Memory::Pointer), .. }, ref given))
                if given.len() == 1 && self.same(given[0], own[0])?
        );
        let content = matches!(
            self.known_applied(binders[2])?,
            Some((Known::Content, ref given)) if given.len() == 1 && self.same(given[0], own[0])?
        );
        Ok(matches!(self.weak_head(binders[0])?, Value::Sort(..))
            && at
            && content
            && self.known_head(binders[3])? == Some(Known::Part)
            && matches!(
                self.weak_head(result)?,
                Value::Sort(Some(Class::Tracked), _)
            ))
    }

    /// Whether a member is `View(T, N)`: a `type` of two parameters and
    /// one constructor, whose first field is `function (x: T) -> N`, the
    /// number of a value, which the row of `Equal` at a declared former
    /// reads (`equality.rs`, `row_of_view`). O(its binders).
    fn is_view(&mut self, global: Global) -> Rule<bool> {
        let Some((_, 2)) = self.former_type(global)? else {
            return Ok(false);
        };
        let [constructor] = self.constructor_types(global)?[..] else {
            return Ok(false);
        };
        if !matches!(self.weak_head(constructor)?, Value::FunctionType(_)) {
            return Ok(false);
        }
        let mut telescope = self.telescope(constructor)?;
        if telescope.count() < 3 {
            return Ok(false);
        }
        let of = self.bind(&mut telescope)?;
        let system = self.bind(&mut telescope)?;
        let number = self.parameter(&telescope)?;
        let Some((types, _, result)) = self.opened_binders(number, 1)? else {
            return Ok(false);
        };
        Ok(self.same(types[0], of)? && self.same(result, system)?)
    }

    /// Whether a member is the instance of `View` at `former`
    /// (`Known::ViewOf`): its type, past the binders of the former in
    /// order, is `View` at the former applied to them, and a number system
    /// any. So the row of `Equal` applies it to the arguments of the former
    /// as they stand. O(the binders).
    fn is_view_instance(&mut self, global: Global, view: Global, former: Global) -> Rule<bool> {
        let declared = self.state.type_by_rule(&self.work, former)?;
        let arity = match self.weak_head(declared)? {
            Value::FunctionType(_) => self.telescope(declared)?.count(),
            _ => 0,
        };
        let mut type_ = self.state.type_by_rule(&self.work, global)?;
        let mut parameters = Vec::with_capacity(arity as usize);
        if let Value::FunctionType(_) = self.weak_head(type_)? {
            let mut telescope = self.telescope(type_)?;
            if telescope.count() != arity {
                return Ok(false);
            }
            while telescope.given() < telescope.count() {
                parameters.push(self.bind(&mut telescope)?);
            }
            type_ = self.result(&telescope)?;
        }
        if parameters.len() != arity as usize {
            return Ok(false);
        }
        let Value::Rigid(trait_) = self.weak_head(type_)? else {
            return Ok(false);
        };
        let trait_ = self.state.region.rigids[trait_.0];
        let given = trait_
            .arguments
            .unwrap_or(crate::rules::value::Arguments::NONE);
        if !self.state.same_global(trait_.global(), view) || given.count() != 2 {
            return Ok(false);
        }
        let of = self.argument_at(given, 0)?;
        let Value::Rigid(head) = self.weak_head(of)? else {
            return Ok(false);
        };
        let node = self.state.region.rigids[head.0];
        if !self.state.same_global(node.global(), former) {
            return Ok(false);
        }
        let arguments = node
            .arguments
            .unwrap_or(crate::rules::value::Arguments::NONE);
        if arguments.count() != arity as usize {
            return Ok(false);
        }
        for (position, parameter) in parameters.into_iter().enumerate() {
            let argument = self.argument_at(arguments, position)?;
            let (Value::Local(given), Value::Local(bound)) = (self.weak_head(argument)?, parameter)
            else {
                return Ok(false);
            };
            if given != bound {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The instance of a judgment at a declared former, from the table of
    /// instances (`language/tokens.md`, The table of instances): the
    /// mention the block in work states it read in the role
    /// `Stating::Instance` of the former, evaluated. Its member was checked
    /// to be such an instance when its block was admitted
    /// (`Known::Instance`), whether a definition proves it or an
    /// `external` assumes it; its type gives the premises, the binders of
    /// a function type. None where the block states none: the former has
    /// no instance of the judgment. O(1) past evaluating the mention.
    ///
    /// # Errors
    ///
    /// `NoRule` where the block states another member there, and the
    /// bound of the check.
    pub fn instance_at(
        &mut self,
        judgment: Judgment,
        block: &'s Arc<Block>,
        former: Member,
    ) -> Result<Option<Value>, Wrong> {
        Ok(self
            .stated_mention(Stating::Instance(judgment), Some((block, former)))?
            .map(|(_, value)| value))
    }

    /// The premises of the instance of `judgment` at the declared former a
    /// type is, at its arguments: each judgment its instance asks, and
    /// the type it asks it of (`Known::Instance`, whose shape gives the
    /// former's binders first, so the instance is applied to the
    /// arguments as they stand). None where the block states no instance:
    /// the former does not have the property. A former of the block in
    /// work has none, since no block before it can declare one. O(the
    /// binders of the instance), past evaluating its mention.
    ///
    /// # Errors
    ///
    /// `NoRule` where the block states another member, `Malformed` where
    /// the instance is not of that shape, and the bound of the check.
    pub(crate) fn instance_premises(
        &mut self,
        judgment: Judgment,
        node: RigidNode,
    ) -> Rule<Option<Premises>> {
        let former = node.global();
        let Some(block) = self.state.block_of(former) else {
            return Ok(None);
        };
        let Some((_, instance)) =
            self.stated_mention(Stating::Instance(judgment), Some((block, former.member)))?
        else {
            return Ok(None);
        };
        // Its type at the reading the block states it read it under.
        let mention = match instance {
            Value::Rigid(rigid) => self.state.region.rigids[rigid.0].mention,
            Value::Neutral(neutral) => match self.state.region.neutrals[neutral.0].head {
                Head::Member(rigid) => self.state.region.rigids[rigid.0].mention,
                Head::Definition(mention) => mention,
                _ => return Err(Wrong::Malformed.into()),
            },
            _ => return Err(Wrong::Malformed.into()),
        };
        let type_ = self.state.declared_type(&self.work, mention)?;
        let arguments = node
            .arguments
            .unwrap_or(crate::rules::value::Arguments::NONE);
        // The instance of `Splits` is of `Fractional`, over the former's
        // binders but its part (`is_instance`).
        let part = match judgment {
            Judgment::Splits => {
                let declared = self.state.type_by_rule(&self.work, former)?;
                self.part_binder(declared)?
                    .map(|(position, _)| position as usize)
            }
            _ => None,
        };
        let mut premises = Vec::new();
        if self.judgment_goal(type_)?.is_none()
            && let Value::FunctionType(_) = self.weak_head(type_)?
        {
            let mut telescope = self.telescope(type_)?;
            for position in 0..arguments.count() {
                if Some(position) == part {
                    continue;
                }
                let argument = self.argument_at(arguments, position)?;
                self.give(&mut telescope, argument)?;
            }
            while telescope.given() < telescope.count() {
                let premise = self.parameter(&telescope)?;
                premises.push(match self.judgment_goal(premise)? {
                    Some((judgment, part)) => Premise::Judged(judgment, part),
                    None => Premise::Fact(premise),
                });
                self.bind(&mut telescope)?;
            }
        } else if arguments.count() > usize::from(part.is_some()) {
            return Err(Wrong::Malformed.into());
        }
        Ok(Some(premises))
    }

    /// Whether a member is stated to be `known`, companions aside.
    pub(crate) fn is_known(&self, global: Global, known: fn(Known) -> bool) -> bool {
        self.known_name(global).is_some_and(known)
    }

    /// The operation of a number system a member is stated to be, and
    /// the name its system is stated to be. O(1).
    ///
    /// # Errors
    ///
    /// Where the block names its system wrongly.
    pub(crate) fn operation_of(
        &mut self,
        global: Global,
    ) -> Result<Option<(Operation, Option<Known>)>, Wrong> {
        let Some(Known::Operation { operation, of }) = self.known_name(global) else {
            return Ok(None);
        };
        let of = self.companion(global, of)?;
        Ok(Some((operation, self.known_name(of))))
    }

    /// The member a known name names beside itself: `target` is written
    /// in the block of `of`.
    pub(crate) fn companion(&mut self, of: Global, target: Target) -> Result<Global, Wrong> {
        self.state.companion(&self.work, of, target)
    }

    /// The member the block in work states it read beside its terms in
    /// the role `stating` of the member `member` of `block`, and its
    /// mention evaluated, checked to be stated that role of that member,
    /// so whoever gave it is taken on trust in nothing. A frozen block
    /// states the mention (`stated_reads`); a run that writes writes it.
    /// None where there is no such mention. O(1) past evaluating the
    /// mention.
    ///
    /// # Errors
    ///
    /// `NoRule` where the mention is of a member of another role or that
    /// names another member, and the bound of the check.
    pub(crate) fn stated_mention(
        &mut self,
        stating: Stating,
        named: Option<(&'s Arc<Block>, Member)>,
    ) -> Result<Option<StatedMention>, Wrong> {
        let value = match self.stated_read(stating, named)? {
            None => return Ok(None),
            Some(ReadInRole::Stated(mention)) => self.evaluate(mention, Environment::EMPTY)?,
            Some(ReadInRole::Scope(block, member)) => {
                let at = self.state.reading_of(block)?;
                let mention = self
                    .state
                    .mention_of(&self.work, at, Target::Own(member), None)?;
                self.state.member(&self.work, mention)?
            }
        };
        // A member alone: a definition waits as its head until opened.
        let found = match value {
            Value::Rigid(rigid) => self.state.region.rigids[rigid.0].global(),
            Value::Neutral(neutral) => match self.state.region.neutrals[neutral.0] {
                NeutralNode {
                    head: Head::Member(rigid),
                    elimination: None,
                    ..
                } => self.state.region.rigids[rigid.0].global(),
                NeutralNode {
                    head: Head::Definition(mention),
                    elimination: None,
                    of: None,
                    ..
                } => mention.global(),
                _ => return Err(Wrong::NoRule),
            },
            _ => return Err(Wrong::NoRule),
        };
        let names = match stating {
            Stating::Rule => Some(found),
            _ => match self.known_name(found).and_then(Known::stating) {
                Some((stated, Some(target))) if stated == stating => {
                    Some(self.companion(found, target)?)
                }
                Some((stated, None)) if stated == stating => None,
                _ => return Err(Wrong::NoRule),
            },
        };
        let same = match (names, named) {
            (Some(names), Some((block, member))) => {
                self.state
                    .block_of(names)
                    .is_some_and(|of| Arc::ptr_eq(of, block))
                    && names.member == member
            }
            (None, None) => true,
            _ => false,
        };
        if !same {
            return Err(Wrong::NoRule);
        }
        Ok(Some((found, value)))
    }

    /// The member the block in work read in the role `stating` of
    /// `named`. It is the one its row answers (`stated.rs`), from the rows
    /// the driver gives, whatever the block states; a rule's lemma names
    /// itself. A run that writes writes the mention, once a member, at a
    /// site of its own where its block has levels. A frozen block states
    /// it, and the admission refuses one that states another member than
    /// a row it asked answers, or one where none answers
    /// (`Kernel::admit`). Where it states none, the order its elaboration
    /// unfolded in found what it needed another way: none is read where
    /// that only refuses more, and the member the row answers, at no site,
    /// where it would skip a check (`absent`). O(1) expected.
    fn stated_read(
        &mut self,
        stating: Stating,
        named: Option<(&'s Arc<Block>, Member)>,
    ) -> Result<Option<ReadInRole<'s>>, Wrong> {
        let member = match (stating, named) {
            (Stating::Rule, named) => named,
            _ => self.stated_row(crate::rules::stated::StatedRow::stating(stating, named)),
        };
        if let Some(stated) = self.stated_reads {
            let named = named
                .map(|(block, member)| crate::rules::rules_in_force::Symbol::of(block, member));
            let mention = stated.get(&(stating, named)).copied();
            return Ok(match (stating, member, mention) {
                (Stating::Rule, _, mention) => {
                    mention.map(|(mention, _)| ReadInRole::Stated(mention))
                }
                (_, Some((block, member)), Some((mention, mentions)))
                    if mentions == crate::rules::rules_in_force::Symbol::of(block, member) =>
                {
                    Some(ReadInRole::Stated(mention))
                }
                (_, Some((block, member)), None) if absent(stating) == Absent::SkipsACheck => {
                    Some(ReadInRole::Scope(block, member))
                }
                _ => None,
            });
        }
        if !self.writes() {
            return Ok(None);
        }
        let Some((block, member)) = member else {
            return Ok(None);
        };
        if let Some(mention) = self.work.stated_read(block, member) {
            return Ok(Some(ReadInRole::Stated(mention)));
        }
        let site = match block.has_levels() {
            true => Some(self.new_site()?),
            false => None,
        };
        Ok(self
            .work
            .state_read(block, member, site)
            .map(ReadInRole::Stated))
    }

    /// The member a row answers, a known name alone, applied to values,
    /// for a run that writes: `Content(held)` and `List(content)`, the
    /// type of the cells of an array of an unknown, which the run writes
    /// into terms, so the mention has a site of its own where its block
    /// has levels. The member is checked to be stated `known`. None for
    /// a run that reads, and where no member answers. The binders these
    /// take are types, so the application is the raw one, as the rules
    /// apply what they built. O(the values), past evaluating the mention.
    ///
    /// # Errors
    ///
    /// `NoRule` where the member answers the row and is not stated
    /// `known`, and the bound of the check.
    pub(crate) fn library_applied(
        &mut self,
        row: crate::rules::stated::StatedRow,
        known: Known,
        values: &[Value],
    ) -> Result<Option<Value>, Wrong> {
        if !self.writes() {
            return Ok(None);
        }
        let Some((block, member)) = self.stated_row(row) else {
            return Ok(None);
        };
        if block.known(member) != Some(known) {
            return Err(Wrong::NoRule);
        }
        let site = match block.has_levels() {
            true => Some(self.new_site()?),
            false => None,
        };
        let Some(target) = self.work.import_at(block, member, site) else {
            return Ok(None);
        };
        let root = self.state.root;
        let mention = self.state.mention(&self.work, root, target, site)?;
        Ok(Some(self.applied_to(mention, values)?))
    }

    /// Gives a check that reads a frozen block what the block states it
    /// read beside its terms.
    pub(crate) fn reading_stated(&mut self, stated: &'s StatedReads) {
        self.stated_reads = Some(stated);
    }

    /// A known former alone, as a value: the mention of it by a rule,
    /// read under the reading `at` (`State::unsited`).
    pub(crate) fn known_value(&mut self, global: Global, at: Instance) -> Result<Value, Wrong> {
        let mention = self.state.unsited(global, at)?;
        Ok(Value::Rigid(self.state.rigid_member(mention)))
    }

    /// Checks that a member of the block in work has the shape of the
    /// known name it is stated to be; a member that states none stands.
    ///
    /// # Errors
    ///
    /// `KnownShape` where the shape is another, and what the rules
    /// refuse.
    pub fn stated_known(&mut self, member: Member) -> Rule<()> {
        let Some(known) = self.work.known(member) else {
            return Ok(());
        };
        let root = self.state.root;
        let global = self.state.resolve(&self.work, root, Target::Own(member));
        let holds = self.levels_aside(|check| check.known_holds(global, known))?;
        if holds {
            Ok(())
        } else {
            Err(Wrong::KnownShape.into())
        }
    }

    fn known_holds(&mut self, global: Global, known: Known) -> Rule<bool> {
        Ok(match known {
            Known::Instance { judgment, former } => {
                let former = self.companion(global, former)?;
                self.is_instance(global, judgment, former)?
            }
            Known::View => self.is_view(global)?,
            Known::ViewOf { view, former } => {
                let view = self.companion(global, view)?;
                let former = self.companion(global, former)?;
                self.is_known(view, |known| known == Known::View)
                    && self.is_view_instance(global, view, former)?
            }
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
            Known::Judged(judgment) => self.reads_a_property(global, judgment)?,
            Known::Fractional => self.is_fractional(global)?,
            Known::Divisible => self.is_divisible(global)?,
            Known::Shelled => self.is_shelled(global)?,
            Known::Former {
                table,
                memory,
                cells,
            } => {
                let cells = match cells {
                    Some([list, content]) => {
                        let list = self.companion(global, list)?;
                        let content = self.companion(global, content)?;
                        self.is_known(list, |known| known == Known::List)
                            && self.is_known(content, |known| known == Known::Content)
                    }
                    None => true,
                };
                // The cells are stated of the `Array` alone, and always.
                cells
                    && cells_stated(table, cells_given(known))
                    && self.is_table_former(global, table)?
                    && self.is_memory_former(global, memory)?
            }
            Known::Layout => self.is_layout(global)?,
            Known::Lane => self.is_lane(global)?,
            Known::VectorLiteral => self.is_vector_literal(global)?,
            Known::Rep { layout } => {
                let layout = self.companion(global, layout)?;
                self.is_known(layout, |known| known == Known::Layout) && self.is_rep(global)?
            }
            Known::RepWord { word, rep } => {
                let rep = self.companion(global, rep)?;
                self.is_known(rep, |known| matches!(known, Known::Rep { .. }))
                    && self.is_rep_word(global, word)?
            }
            Known::Allocates => self.is_allocator(global)?,
            Known::StaticAddress => self.is_static_address(global)?,
            Known::AtOffset => {
                self.is_address_at_offset(global, crate::rules::cells::AT_OFFSET_BINDERS)?
            }
            Known::Retype => {
                self.is_address_at_offset(global, crate::rules::cells::RETYPE_BINDERS)?
            }
            Known::Outer => self.is_outer(global)?,
            Known::Packing { packs, unaligned } => {
                let unaligned = self.companion(global, unaligned)?;
                self.is_known(unaligned, |known| {
                    matches!(
                        known,
                        Known::Former {
                            table: Some(luminus_terms::Table::Unaligned),
                            ..
                        }
                    )
                }) && self.is_packing(global, unaligned, packs)?
            }
            Known::FromBits { bits_of } => {
                let bits_of = self.companion(global, bits_of)?;
                self.is_known(bits_of, |known| {
                    matches!(
                        known,
                        Known::NumberOf {
                            number: NumberOf::Bits,
                            ..
                        }
                    )
                }) && self.is_from_bits(global)?
            }
            Known::Depth { natural } => {
                let natural = self.companion(global, natural)?;
                self.is_known(natural, |known| known == Known::Natural)
                    && self.is_depth(global, natural)?
            }
            Known::Nodes { natural } => {
                let natural = self.companion(global, natural)?;
                self.is_known(natural, |known| known == Known::Natural)
                    && self.is_nodes(global, natural)?
            }
            Known::Computes { equal } => {
                let equal = self.companion(global, equal)?;
                self.is_known(equal, |known| matches!(known, Known::Equal { .. }))
                    && self.is_computes(global, equal)?
            }
            Known::Gives => self.is_gives(global)?,
            Known::Natural => self.is_natural(global)?,
            Known::Integer { natural } => {
                let natural = self.companion(global, natural)?;
                self.is_known(natural, |known| known == Known::Natural)
                    && self.is_integer(global, natural)?
            }
            Known::List => self.is_list(global)?,
            Known::Content => self.is_content(global)?,
            Known::ArrayLength => self.is_array_length(global)?,
            Known::Replicate => self.is_replicate(global)?,
            Known::Frame => self.is_frame(global)?,
            Known::EndCell => self.is_end_cell(global)?,
            Known::Held => matches!(
                self.state.declaration(&self.work, global, Part::Kind),
                Some(Declaration::External { .. })
            ),
            Known::Opened => self.is_opened(global)?,
            Known::Instruction(instruction) => self.is_instruction(global, instruction)?,
            Known::Wait { at } => self.is_wait(global, at)?,
            Known::Sign => self.is_enumeration(global, 2)?,
            Known::Width => self.is_enumeration(global, 4)?,
            Known::Part | Known::Rational => self.is_part(global)?,
            Known::Fraction {
                of,
                top,
                bottom,
                signed,
            } => {
                let of = self.companion(global, of)?;
                let top = self.companion(global, top)?;
                let bottom = self.companion(global, bottom)?;
                self.is_fraction(global, [of, top, bottom], signed)?
            }
            Known::FractionLaw { law, of } => {
                let of = self.companion(global, of)?;
                self.stated_law(global, law, of)?
            }
            Known::FixedInteger { sign, width } => {
                let sign = self.companion(global, sign)?;
                let width = self.companion(global, width)?;
                self.is_known(sign, |known| known == Known::Sign)
                    && self.is_known(width, |known| known == Known::Width)
                    && self.is_fixed_integer(global, sign, width)?
            }
            Known::Operation { operation, of } => {
                let of = self.companion(global, of)?;
                self.stated_operation(global, operation, of)?
            }
            Known::NumberOf { number, of } => {
                let of = self.companion(global, of)?;
                self.stated_number(global, number, of)?
            }
        })
    }

    /// Whether a member stated to be an operation of the number system
    /// `of` is that operation. The check follows how the system is
    /// built: an operation the `Natural` computes in binary, by the
    /// equations that define it (`stated_computed`); any other of the
    /// `Natural` or the `Integer`, by the reading at each run of
    /// constructors of its operands (`reading.rs`, `stated_by_reading`);
    /// one of a fraction type, by its body (`stated_fraction_function`,
    /// `stated_fraction_order`).
    fn stated_operation(&mut self, global: Global, operation: Operation, of: Global) -> Rule<bool> {
        Ok(match self.known_name(of) {
            Some(Known::Natural)
                if crate::rules::numbers::computed_operands(operation).is_some() =>
            {
                // The definition alone answers for its equations.
                let computing = std::mem::replace(&mut self.state.computing, false);
                let holds = self.stated_computed(global, operation, of);
                self.state.computing = computing;
                holds?
            }
            Some(Known::Natural | Known::Integer { .. }) => {
                self.stated_by_reading(global, operation, of)?
            }
            Some(Known::Fraction { .. }) => match operation {
                Operation::Less => self.stated_fraction_order(global, true, of)?,
                Operation::LessOrEqual { .. } => self.stated_fraction_order(global, false, of)?,
                _ => self.stated_fraction_function(global, operation, of)?,
            },
            _ => false,
        })
    }

    /// Whether a member stated to be a view of a type into the number
    /// system `result` is that view: declared, of the type its rule
    /// reads.
    fn stated_number(&mut self, global: Global, view: NumberOf, result: Global) -> Rule<bool> {
        let fixed = match view {
            NumberOf::Bits => {
                // Declared, from a precision and a float to the `Natural`.
                return Ok(self.is_known(result, |known| known == Known::Natural)
                    && self.is_bits_of(global)?);
            }
            NumberOf::Natural { fixed } | NumberOf::Integer { fixed } => fixed,
        };
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let signed = matches!(view, NumberOf::Integer { .. });
        {
            // Declared, from an integer of a fixed type to its number.
            let of = if signed {
                self.is_known(result, |known| matches!(known, Known::Integer { .. }))
            } else {
                self.is_known(result, |known| known == Known::Natural)
            };
            let fixed = self.companion(global, fixed)?;
            if !(of
                && self.is_known(fixed, |known| matches!(known, Known::FixedInteger { .. }))
                && matches!(
                    self.state.declaration(&self.work, global, Part::Kind),
                    Some(Declaration::External { .. })
                ))
            {
                return Ok(false);
            }
            // `function (width: Width, x: FixedInteger(.Unsigned, width))
            // -> Natural`, or `function (sign: Sign, width: Width, x:
            // FixedInteger(sign, width)) -> Integer`: the row of two
            // such integers calls it at the arguments of their type
            // (`equality.rs`).
            let Some(Known::FixedInteger { sign, width }) = self.known_name(fixed) else {
                return Ok(false);
            };
            let (sign, width) = (self.companion(fixed, sign)?, self.companion(fixed, width)?);
            let Some((types, variables, to)) = self.opened_binders(type_, 2 + u32::from(signed))?
            else {
                return Ok(false);
            };
            let keys = match signed {
                true => {
                    if !(self.is_bare(types[0], sign)? && self.is_bare(types[1], width)?) {
                        return Ok(false);
                    }
                    [variables[0], variables[1]]
                }
                false => {
                    if !self.is_bare(types[0], width)? {
                        return Ok(false);
                    }
                    // The first constructor of the sign, with no argument.
                    let sign = self.state.by_rule(sign)?;
                    let Some(unsigned) = self.state.constructor_mention(&self.work, sign, 0) else {
                        return Ok(false);
                    };
                    let unsigned = self.state.region.rigid(RigidNode {
                        mention: unsigned,
                        arguments: None,
                    });
                    let Value::Rigid(unsigned) = unsigned else {
                        return Err(Wrong::Malformed.into());
                    };
                    [Value::Rigid(unsigned), variables[0]]
                }
            };
            let last = types[types.len() - 1];
            Ok(self.is_at(last, fixed, &keys)? && self.is_bare(to, result)?)
        }
    }

    /// Whether a member stated to be an operation the `Natural` computes
    /// in binary is that operation: its type, and the equations that
    /// define it on `.Zero` and `.Successor` (`numbers.rs`), each
    /// compared on variables by conversion while nothing is computed in
    /// binary.
    fn stated_computed(
        &mut self,
        global: Global,
        operation: Operation,
        natural: Global,
    ) -> Rule<bool> {
        let type_ = self.state.type_by_rule(&self.work, global)?;
        if !matches!(
            self.state.declaration(&self.work, global, Part::Body),
            Some(Declaration::Definition { .. })
        ) {
            return Ok(false);
        }
        let Some((_, operands)) = crate::rules::numbers::computed_operands(operation) else {
            return Ok(false);
        };
        let Some((types, _, result)) = self.opened_binders(type_, operands)? else {
            return Ok(false);
        };
        for type_ in types {
            if !self.is_bare(type_, natural)? {
                return Ok(false);
            }
        }
        // The sum a product and a power of two go by is itself the sum
        // of this `Natural`.
        let sum_of = |check: &mut Self, sum: Target| -> Rule<Option<Global>> {
            let sum = check.companion(global, sum)?;
            let Some(Known::Operation {
                operation: Operation::Sum,
                of,
            }) = check.known_name(sum)
            else {
                return Ok(None);
            };
            let of = check.companion(sum, of)?;
            Ok(check.state.same_global(of, natural).then_some(sum))
        };
        let of = self.state.bare(natural)?;
        let type_ = Value::Rigid(of);
        let function = self.state.defined(global)?;
        let zero = self.state.constructed(&self.work, of, 0, Arguments::NONE)?;
        let next = |check: &mut Self, value| {
            let arguments = check.state.run_of(&[value]);
            check.state.constructed(&check.work, of, 1, arguments)
        };
        let at = |check: &mut Self, function, values: &[Value]| {
            let arguments = check.state.run_of(values);
            check.state.applied(&check.work, function, arguments)
        };
        let [a, b, c, d] = [(); 4].map(|()| self.state.region.local(type_));
        let (after_a, after_b) = (next(self, a)?, next(self, b)?);
        // Each equation is a pair of values that must convert.
        let mut equations = Vec::new();
        match operation {
            Operation::Sum => {
                if !self.is_bare(result, natural)? {
                    return Ok(false);
                }
                equations.push((at(self, function, &[zero, b])?, b));
                let inner = at(self, function, &[a, b])?;
                equations.push((at(self, function, &[after_a, b])?, next(self, inner)?));
            }
            Operation::Difference => {
                if !self.is_bare(result, natural)? {
                    return Ok(false);
                }
                equations.push((at(self, function, &[a, zero])?, a));
                equations.push((at(self, function, &[zero, after_b])?, zero));
                equations.push((
                    at(self, function, &[after_a, after_b])?,
                    at(self, function, &[a, b])?,
                ));
            }
            Operation::Half => {
                if !self.is_bare(result, natural)? {
                    return Ok(false);
                }
                let one = next(self, zero)?;
                let two_more = next(self, after_a)?;
                equations.push((at(self, function, &[zero])?, zero));
                equations.push((at(self, function, &[one])?, zero));
                let inner = at(self, function, &[a])?;
                equations.push((at(self, function, &[two_more])?, next(self, inner)?));
            }
            Operation::Product { sum } => {
                let Some(sum) = sum_of(self, sum)? else {
                    return Ok(false);
                };
                if !self.is_bare(result, natural)? {
                    return Ok(false);
                }
                let sum = self.state.defined(sum)?;
                equations.push((at(self, function, &[zero, b])?, zero));
                let inner = at(self, function, &[a, b])?;
                equations.push((
                    at(self, function, &[after_a, b])?,
                    at(self, sum, &[b, inner])?,
                ));
            }
            Operation::PowerOfTwo { sum } => {
                let Some(sum) = sum_of(self, sum)? else {
                    return Ok(false);
                };
                if !self.is_bare(result, natural)? {
                    return Ok(false);
                }
                let sum = self.state.defined(sum)?;
                equations.push((at(self, function, &[zero])?, next(self, zero)?));
                let inner = at(self, function, &[a])?;
                equations.push((
                    at(self, function, &[after_a])?,
                    at(self, sum, &[inner, inner])?,
                ));
            }
            Operation::QuotientCount => {
                if !self.is_bare(result, natural)? {
                    return Ok(false);
                }
                // `b` is the divisor less one, `c` the count, `d` the
                // countdown.
                let (after_c, after_d) = (next(self, c)?, next(self, d)?);
                equations.push((at(self, function, &[zero, b, c, d])?, c));
                equations.push((
                    at(self, function, &[after_a, b, c, zero])?,
                    at(self, function, &[a, b, after_c, b])?,
                ));
                equations.push((
                    at(self, function, &[after_a, b, c, after_d])?,
                    at(self, function, &[a, b, c, d])?,
                ));
            }
            Operation::RemainderCount => {
                if !self.is_bare(result, natural)? {
                    return Ok(false);
                }
                let after_c = next(self, c)?;
                equations.push((at(self, function, &[zero, b, c])?, c));
                equations.push((
                    at(self, function, &[after_a, b, zero])?,
                    at(self, function, &[a, b, b])?,
                ));
                equations.push((
                    at(self, function, &[after_a, b, after_c])?,
                    at(self, function, &[a, b, c])?,
                ));
            }
            Operation::LessOrEqual { unit, empty } => {
                let (unit, empty) = (
                    self.companion(global, unit)?,
                    self.companion(global, empty)?,
                );
                if !(self.is_known(unit, |known| known == Known::Unit)
                    && self.is_known(empty, |known| known == Known::Empty)
                    && self.is_proposition_sort(result)?)
                {
                    return Ok(false);
                }
                let (unit, empty) = (self.bare_type(unit)?, self.bare_type(empty)?);
                equations.push((at(self, function, &[zero, b])?, unit));
                equations.push((at(self, function, &[after_a, zero])?, empty));
                equations.push((
                    at(self, function, &[after_a, after_b])?,
                    at(self, function, &[a, b])?,
                ));
            }
            Operation::SignedDifference { integer } => {
                let integer = self.companion(global, integer)?;
                let Some(Known::Integer {
                    natural: of_integer,
                }) = self.known_name(integer)
                else {
                    return Ok(false);
                };
                let of_integer = self.companion(integer, of_integer)?;
                if !(self.state.same_global(of_integer, natural)
                    && self.is_bare(result, integer)?)
                {
                    return Ok(false);
                }
                let integer = self.state.bare(integer)?;
                let signed = |check: &mut Self, constructor, value| {
                    let arguments = check.state.run_of(&[value]);
                    check
                        .state
                        .constructed(&check.work, integer, constructor, arguments)
                };
                let non_negative = IntegerForm::NonNegative.number() as usize;
                let negative = IntegerForm::Negative.number() as usize;
                equations.push((
                    at(self, function, &[a, zero])?,
                    signed(self, non_negative, a)?,
                ));
                equations.push((
                    at(self, function, &[zero, after_b])?,
                    signed(self, negative, b)?,
                ));
                equations.push((
                    at(self, function, &[after_a, after_b])?,
                    at(self, function, &[a, b])?,
                ));
            }
            Operation::Negation
            | Operation::Quotient
            | Operation::Remainder
            | Operation::FlooredQuotient
            | Operation::Modulo
            | Operation::Minimum
            | Operation::Maximum
            | Operation::Inverse
            | Operation::Less => return Ok(false),
        }
        for (left, right) in equations {
            if !self.same(left, right)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A `type` of no binder as a value, mentioned by a rule.
    fn bare_type(&mut self, global: Global) -> Result<Value, Wrong> {
        let root = self.state.root;
        self.known_value(global, root)
    }

    /// Whether a type is a member alone.
    fn is_bare(&mut self, type_: Value, global: Global) -> Result<bool, Wrong> {
        self.is_at(type_, global, &[])
    }

    /// A `type` of no binder and two constructors, the first of no
    /// field and the second of one field of the type itself.
    fn is_natural(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 0)) = self.former_type(global)? else {
            return Ok(false);
        };
        if !matches!(self.weak_head(type_)?, Value::Sort(..)) {
            return Ok(false);
        }
        let [zero, successor] = self.constructor_types(global)?[..] else {
            return Ok(false);
        };
        if !self.is_bare(zero, global)? {
            return Ok(false);
        }
        let Some((types, _, result)) = self.opened_binders(successor, 1)? else {
            return Ok(false);
        };
        Ok(self.is_bare(types[0], global)? && self.is_bare(result, global)?)
    }

    /// A `type` of no binder.
    fn is_part(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 0)) = self.former_type(global)? else {
            return Ok(false);
        };
        Ok(matches!(self.weak_head(type_)?, Value::Sort(..)))
    }

    /// `of` a `type` of no binder, with `top` of it to its numbers, the
    /// `Integer` where `signed` and the `Natural` otherwise, `bottom` of
    /// it to the `Natural`, and the member `fraction` of those two to it.
    fn is_fraction(
        &mut self,
        fraction: Global,
        [global, top, bottom]: [Global; 3],
        signed: bool,
    ) -> Rule<bool> {
        let Some((type_, 0)) = self.former_type(global)? else {
            return Ok(false);
        };
        if !matches!(self.weak_head(type_)?, Value::Sort(..)) {
            return Ok(false);
        }
        let number = |check: &mut Self, type_: Value, signed: bool| {
            Ok::<_, Wrong>(match check.known_head(type_)? {
                Some(Known::Natural) => !signed,
                Some(Known::Integer { .. }) => signed,
                _ => false,
            })
        };
        for (member, signed) in [(top, signed), (bottom, false)] {
            let type_ = self.state.type_by_rule(&self.work, member)?;
            let Some((types, _, result)) = self.opened_binders(type_, 1)? else {
                return Ok(false);
            };
            if !(self.is_bare(types[0], global)? && number(self, result, signed)?) {
                return Ok(false);
            }
        }
        let type_ = self.state.type_by_rule(&self.work, fraction)?;
        let Some((types, _, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        Ok(number(self, types[0], signed)?
            && number(self, types[1], false)?
            && self.is_bare(result, global)?)
    }

    /// A `type` of no binder and two constructors, each of one field of
    /// `natural`.
    fn is_integer(&mut self, global: Global, natural: Global) -> Rule<bool> {
        let Some((type_, 0)) = self.former_type(global)? else {
            return Ok(false);
        };
        if !matches!(self.weak_head(type_)?, Value::Sort(..)) {
            return Ok(false);
        }
        let constructors = self.constructor_types(global)?;
        if constructors.len() != 2 {
            return Ok(false);
        }
        for constructor in constructors {
            let Some((types, _, result)) = self.opened_binders(constructor, 1)? else {
                return Ok(false);
            };
            if !(self.is_bare(types[0], natural)? && self.is_bare(result, global)?) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A `type` of one parameter, a type, and two constructors: the
    /// first of no field, the second of a value of the parameter and of
    /// a value of the type at it.
    fn is_list(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 1)) = self.former_type(global)? else {
            return Ok(false);
        };
        let Some((types, _, result)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        if !(matches!(self.weak_head(types[0])?, Value::Sort(..))
            && matches!(self.weak_head(result)?, Value::Sort(..)))
        {
            return Ok(false);
        }
        let [empty, prepend] = self.constructor_types(global)?[..] else {
            return Ok(false);
        };
        let Some((_, own, result)) = self.opened_binders(empty, 1)? else {
            return Ok(false);
        };
        if !self.is_at(result, global, &[own[0]])? {
            return Ok(false);
        }
        let Some((types, own, result)) = self.opened_binders(prepend, 3)? else {
            return Ok(false);
        };
        Ok(self.same(types[1], own[0])?
            && self.is_at(types[2], global, &[own[0]])?
            && self.is_at(result, global, &[own[0]])?)
    }

    /// `Content`: a `type` of one parameter, a type, and two
    /// constructors, the first of no field and the second of one of the
    /// parameter.
    fn is_content(&mut self, global: Global) -> Rule<bool> {
        let Some((type_, 1)) = self.former_type(global)? else {
            return Ok(false);
        };
        let Some((types, _, result)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        if !(matches!(self.weak_head(types[0])?, Value::Sort(..))
            && matches!(self.weak_head(result)?, Value::Sort(..)))
        {
            return Ok(false);
        }
        let [empty, initialized] = self.constructor_types(global)?[..] else {
            return Ok(false);
        };
        let Some((_, own, result)) = self.opened_binders(empty, 1)? else {
            return Ok(false);
        };
        if !self.is_at(result, global, &[own[0]])? {
            return Ok(false);
        }
        let Some((types, own, result)) = self.opened_binders(initialized, 2)? else {
            return Ok(false);
        };
        Ok(self.same(types[1], own[0])? && self.is_at(result, global, &[own[0]])?)
    }

    /// `array_length`: a declared function of a type, a `Natural` and
    /// an `Array` of them, to an `Equal` at the `Natural` whose right
    /// side is the second binder.
    fn is_array_length(&mut self, global: Global) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Some((types, own, result)) = self.opened_binders(type_, 3)? else {
            return Ok(false);
        };
        if !(matches!(self.weak_head(types[0])?, Value::Sort(..))
            && self.known_head(types[1])? == Some(Known::Natural))
        {
            return Ok(false);
        }
        let Some((
            Known::Former {
                table: Some(Table::Array),
                ..
            },
            array,
        )) = self.known_applied(types[2])?
        else {
            return Ok(false);
        };
        if !(array.len() == 2 && self.same(array[0], own[0])? && self.same(array[1], own[1])?) {
            return Ok(false);
        }
        let Some((Known::Equal { .. }, equal)) = self.known_applied(result)? else {
            return Ok(false);
        };
        Ok(equal.len() == 3
            && self.known_head(equal[0])? == Some(Known::Natural)
            && self.same(equal[2], own[1])?)
    }

    /// `replicate`: a definition of a type, a `Natural` and a `T`, to a
    /// `List(T)`, that is the list of `count` copies of the item: at
    /// `.Zero` the empty list, and at `.Successor(a)` the item before the
    /// copies at `a`, each compared on variables by conversion. An array
    /// that repeats an item a count that is no closed number is that list
    /// (`convert.rs`, `repeated_step`), so the equations are what makes it
    /// one.
    fn is_replicate(&mut self, global: Global) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Body),
            Some(Declaration::Definition { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Some((types, own, result)) = self.opened_binders(type_, 3)? else {
            return Ok(false);
        };
        if !matches!(self.weak_head(types[0])?, Value::Sort(..))
            || self.known_head(types[1])? != Some(Known::Natural)
            || !self.same(types[2], own[0])?
        {
            return Ok(false);
        }
        let (Value::Rigid(natural), Value::Rigid(list)) =
            (self.weak_head(types[1])?, self.weak_head(result)?)
        else {
            return Ok(false);
        };
        let Some((Known::List, of)) = self.known_applied(result)? else {
            return Ok(false);
        };
        if !(of.len() == 1 && self.same(of[0], own[0])?) {
            return Ok(false);
        }
        let (element, item) = (own[0], own[2]);
        let count = self.state.region.local(types[1]);
        let function = self.state.defined(global)?;
        let at = |check: &mut Self, values: &[Value]| {
            let arguments = check.state.run_of(values);
            check.state.applied(&check.work, function, arguments)
        };
        let built = |check: &mut Self, of, number, values: &[Value]| {
            let arguments = check.state.run_of(values);
            check.state.constructed(&check.work, of, number, arguments)
        };
        let zero = built(self, natural, 0, &[])?;
        let after = built(self, natural, 1, &[count])?;
        let none = at(self, &[element, zero, item])?;
        let empty = built(self, list, 0, &[element])?;
        let more = at(self, &[element, after, item])?;
        let fewer = at(self, &[element, count, item])?;
        let prepended = built(self, list, 1, &[element, item, fewer])?;
        Ok(self.same(none, empty)? && self.same(more, prepended)?)
    }

    /// `Frame`: a declared former of a type and an address of it to the
    /// `tracked` sort.
    fn is_frame(&mut self, global: Global) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Some((types, own, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        let pointer = matches!(
            self.known_applied(types[1])?,
            Some((Known::Former { table: Some(Table::Address), .. }, ref given))
                if given.len() == 1 && self.same(given[0], own[0])?
        );
        Ok(matches!(self.weak_head(types[0])?, Value::Sort(..))
            && pointer
            && matches!(
                self.weak_head(result)?,
                Value::Sort(Some(luminus_terms::Class::Tracked), _)
            ))
    }

    /// `end_cell`: a declared function to `Unit` with a binder of a
    /// `Frame`.
    fn is_end_cell(&mut self, global: Global) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Some((types, _, result)) = self.opened_binders(type_, 4)? else {
            return Ok(false);
        };
        let mut marks = 0;
        for type_ in types {
            if matches!(self.known_head(type_)?, Some(Known::Frame)) {
                marks += 1;
            }
        }
        Ok(marks == 1 && self.known_head(result)? == Some(Known::Unit))
    }

    /// Whether a type holds the mark of a cell in the frame: the property
    /// of the walk of a type (`walk.rs`, `Holds`).
    pub(crate) fn holds_frame(&mut self, type_: Value) -> Rule<bool> {
        self.walk(
            &mut crate::rules::walk::Holds(crate::rules::walk::Sought::Frame),
            type_,
        )
    }

    /// The instruction of the target a callee is, where it is one, with
    /// the address a sequential one is given (`Known::Instruction`). O(1).
    pub(crate) fn instruction(
        &mut self,
        function: Value,
        telescope: &crate::rules::typing::Telescope,
    ) -> Result<Option<crate::rules::count::Instructed>, Wrong> {
        let Value::Rigid(rigid) = self.state.force(&self.work, function)? else {
            return Ok(None);
        };
        let global = self.state.region.rigids[rigid.0].global();
        let Some(Known::Instruction(instruction)) = self.known_name(global) else {
            return Ok(None);
        };
        let at = match instruction {
            Instruction::Sequential { at } => {
                let given = self.given(telescope);
                (u32::from(at) < given.count)
                    .then(|| self.state.region.value(given.start + u32::from(at)))
                    .flatten()
            }
            Instruction::Value | Instruction::Atomic => None,
        };
        Ok(Some((instruction, at)))
    }

    /// Whether a type holds the token of an invariant that is open, which
    /// only tracked functions pass on (`walk.rs`, `Holds`).
    pub(crate) fn holds_opened(&mut self, type_: Value) -> Rule<bool> {
        self.walk(
            &mut crate::rules::walk::Holds(crate::rules::walk::Sought::Opened),
            type_,
        )
    }

    /// The known name at the weak head of a value, with its arguments;
    /// none for a value that is no known name applied.
    pub fn known_applied(&mut self, value: Value) -> Result<Option<KnownApplied>, Wrong> {
        let Value::Rigid(rigid) = self.weak_head(value)? else {
            return Ok(None);
        };
        let rigid = self.state.region.rigids[rigid.0];
        let Some(known) = self.known_name(rigid.global()) else {
            return Ok(None);
        };
        let given = rigid
            .arguments
            .unwrap_or(crate::rules::value::Arguments::NONE);
        let mut arguments = Vec::with_capacity(given.count());
        for position in 0..given.count() {
            arguments.push(
                self.state
                    .region
                    .value(given.start + position as u32)
                    .ok_or(Wrong::Malformed)?,
            );
        }
        Ok(Some((known, arguments)))
    }

    /// A `type` of no binder whose constructors, that many, have no
    /// field.
    fn is_enumeration(&mut self, global: Global, count: usize) -> Rule<bool> {
        let Some((_, 0)) = self.former_type(global)? else {
            return Ok(false);
        };
        let constructors = self.constructor_types(global)?;
        if constructors.len() != count {
            return Ok(false);
        }
        for constructor in constructors {
            if !self.is_bare(constructor, global)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `Opened`: a declared former to a `tracked` sort of two binders or
    /// more, the one at 1 of a `type` of no binder and three
    /// constructors, the first of no field, the second of one, and the
    /// third of one `List`: the kinds `.Atomic`, `.Local(thread)` and
    /// `.Sequential(cells)` of an invariant.
    fn is_opened(&mut self, global: Global) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        if !matches!(self.weak_head(type_)?, Value::FunctionType(_)) {
            return Ok(false);
        }
        let count = self.telescope(type_)?.count();
        if count < 2 {
            return Ok(false);
        }
        let Some((types, _, result)) = self.opened_binders(type_, count)? else {
            return Ok(false);
        };
        if !matches!(
            self.weak_head(result)?,
            Value::Sort(Some(Class::Tracked), _)
        ) {
            return Ok(false);
        }
        let Value::Rigid(rigid) = self.weak_head(types[1])? else {
            return Ok(false);
        };
        let kind = self.state.region.rigids[rigid.0].global();
        let Some((_, 0)) = self.former_type(kind)? else {
            return Ok(false);
        };
        if !self.is_bare(types[1], kind)? {
            return Ok(false);
        }
        let [atomic, local, sequential] = self.constructor_types(kind)?[..] else {
            return Ok(false);
        };
        if !self.is_bare(atomic, kind)? {
            return Ok(false);
        }
        for (constructor, list) in [(local, false), (sequential, true)] {
            let Some((fields, _, result)) = self.opened_binders(constructor, 1)? else {
                return Ok(false);
            };
            if !self.is_bare(result, kind)?
                || (list && self.known_head(fields[0])? != Some(Known::List))
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// An instruction of the target: a declared function that runs. One on
    /// values takes and gives no token; one on a sequential cell takes an
    /// address at its binder `at`.
    fn is_instruction(&mut self, global: Global, instruction: Instruction) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Value::FunctionType(closure) = self.weak_head(type_)? else {
            return Ok(false);
        };
        let node = self.state.region.closures[closure.0];
        if self.kind_read(node)? != luminus_terms::Kind::Runs {
            return Ok(false);
        }
        let mut telescope = self.telescope_of(closure)?;
        let mut address = false;
        while telescope.given() < telescope.count() {
            let position = telescope.given();
            let mark = self.next_binder(&telescope)?.mark;
            let type_ = self.parameter(&telescope)?;
            match instruction {
                Instruction::Value => {
                    if self.held(mark, type_, Held::Linear)? == Held::Tracked {
                        return Ok(false);
                    }
                }
                Instruction::Sequential { at } if position == u32::from(at) => {
                    address = matches!(
                        self.known_applied(type_)?,
                        Some((
                            Known::Former {
                                table: Some(Table::Address),
                                ..
                            },
                            _
                        ))
                    );
                }
                Instruction::Atomic | Instruction::Sequential { .. } => {}
            }
            self.bind(&mut telescope)?;
        }
        Ok(match instruction {
            Instruction::Value => {
                let result = self.result(&telescope)?;
                self.held(None, result, Held::Linear)? != Held::Tracked
            }
            Instruction::Sequential { .. } => address,
            Instruction::Atomic => true,
        })
    }

    /// `wait` (`Known::Wait`): a declared tracked function with a binder
    /// at `at`, the wait it spends one of, and a binder used once, what it
    /// spends: an observation is made only by an instruction.
    fn is_wait(&mut self, global: Global, at: u8) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Value::FunctionType(closure) = self.weak_head(type_)? else {
            return Ok(false);
        };
        let node = self.state.region.closures[closure.0];
        if self.kind_read(node)? != luminus_terms::Kind::Tracked {
            return Ok(false);
        }
        let mut telescope = self.telescope_of(closure)?;
        if u32::from(at) >= telescope.count() {
            return Ok(false);
        }
        let mut spends = false;
        while telescope.given() < telescope.count() {
            let mark = self.next_binder(&telescope)?.mark;
            let type_ = self.parameter(&telescope)?;
            spends |= matches!(
                self.held(mark, type_, Held::Free)?,
                Held::Linear | Held::Tracked
            );
            self.bind(&mut telescope)?;
        }
        Ok(spends)
    }

    /// A declared former of a `sign` and a `width`.
    fn is_fixed_integer(&mut self, global: Global, sign: Global, width: Global) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Some((types, _, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        Ok(self.is_bare(types[0], sign)?
            && self.is_bare(types[1], width)?
            && matches!(self.weak_head(result)?, Value::Sort(..)))
    }

    fn former_type(&mut self, global: Global) -> Rule<Option<(Value, u32)>> {
        let Some(Declaration::Former { parameters, .. }) =
            self.state.declaration(&self.work, global, Part::Kind)
        else {
            return Ok(None);
        };
        let type_ = self.state.type_by_rule(&self.work, global)?;
        Ok(Some((type_, parameters)))
    }

    fn is_proposition_sort(&mut self, type_: Value) -> Result<bool, Wrong> {
        Ok(matches!(
            self.weak_head(type_)?,
            Value::Sort(Some(Class::Proposition), _)
        ))
    }

    fn is_bare_sort(&mut self, type_: Value) -> Result<bool, Wrong> {
        Ok(matches!(self.weak_head(type_)?, Value::Sort(None, _)))
    }

    fn constructor_types(&mut self, former: Global) -> Rule<Vec<Value>> {
        let mut types = Vec::new();
        for constructor in self.state.constructor_globals(&self.work, former) {
            types.push(self.state.type_by_rule(&self.work, constructor)?);
        }
        Ok(types)
    }

    fn is_unit(&mut self, global: Global) -> Rule<bool> {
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

    fn is_empty(&mut self, global: Global) -> Rule<bool> {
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
    fn is_computes(&mut self, global: Global, equal: Global) -> Rule<bool> {
        let Some(Declaration::Definition { body, .. }) =
            self.state.declaration(&self.work, global, Part::Body)
        else {
            return Ok(false);
        };
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Some((_, variables, result)) = self.opened_binders(type_, 3)? else {
            return Ok(false);
        };
        if !self.is_proposition_sort(result)? {
            return Ok(false);
        }
        let function = self.evaluate(body, crate::rules::value::Environment::EMPTY)?;
        if !matches!(function, Value::Function(_)) {
            return Ok(false);
        }
        let given = self.state.region.reserve(variables.len());
        for (position, variable) in variables.iter().enumerate() {
            self.state
                .region
                .give(given.start + position as u32, *variable);
        }
        let at = self.state.applied(&self.work, function, given)?;
        Ok(self.is_at(at, equal, &variables)?)
    }

    /// `(P: Type) -> Type`, a definition whose body is its binder.
    fn is_gives(&mut self, global: Global) -> Rule<bool> {
        let Some(Declaration::Definition { body, .. }) =
            self.state.declaration(&self.work, global, Part::Body)
        else {
            return Ok(false);
        };
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Some((binders, variables, result)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        if !matches!(self.weak_head(binders[0])?, Value::Sort(..))
            || !matches!(self.weak_head(result)?, Value::Sort(..))
        {
            return Ok(false);
        }
        let function = self.evaluate(body, crate::rules::value::Environment::EMPTY)?;
        if !matches!(function, Value::Function(_)) {
            return Ok(false);
        }
        let given = self.state.region.reserve(1);
        self.state.region.give(given.start, variables[0]);
        let at = self.state.applied(&self.work, function, given)?;
        Ok(self.same(at, variables[0])?)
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
        type_: Value,
        count: u32,
    ) -> Rule<Option<(Vec<Value>, Vec<Value>, Value)>> {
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

    fn same(&mut self, left: Value, right: Value) -> Result<bool, Wrong> {
        self.converts_as_it_stands(left, right)
    }

    /// Whether a type is `former` at exactly these arguments.
    fn is_at(&mut self, type_: Value, former: Global, arguments: &[Value]) -> Result<bool, Wrong> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(false);
        };
        let rigid = self.state.region.rigids[rigid.0];
        let given = rigid
            .arguments
            .unwrap_or(crate::rules::value::Arguments::NONE);
        if !self.state.same_global(rigid.global(), former) || given.count() != arguments.len() {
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
    fn is_equal(&mut self, global: Global) -> Rule<bool> {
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
    fn is_relation(&mut self, type_: Value, of: Value) -> Rule<bool> {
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
    fn is_equivalent(&mut self, global: Global) -> Rule<bool> {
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
        let shapes: [(Value, u32, &[(usize, usize)], (usize, usize), bool); 4] = [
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
                    let applied = self.state.applied(&self.work, own[1], given)?;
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
    fn is_quotient(&mut self, global: Global, equivalent: Global) -> Rule<bool> {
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
        let of_equivalent = self.state.type_by_rule(&self.work, equivalent)?;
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

    /// Whether a declared former has the shape its role in a record in a
    /// cell reads (`cells.rs`): `Pointer` of one type; `Access` of a type,
    /// an address of it, a content of it and a part, to the `tracked`
    /// sort; `Shell` of those, two more and the family it was cut from
    /// (`is_family_type`). O(the binders).
    fn is_memory_former(&mut self, global: Global, memory: Option<Memory>) -> Rule<bool> {
        let count = match memory {
            None => return Ok(true),
            Some(Memory::Pointer) => 1,
            Some(Memory::Access) => 4,
            Some(Memory::Shell) => 7,
        };
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Some((types, own, result)) = self.opened_binders(type_, count)? else {
            return Ok(false);
        };
        if !matches!(self.weak_head(types[0])?, Value::Sort(..)) {
            return Ok(false);
        }
        if memory == Some(Memory::Pointer) {
            return Ok(true);
        }
        let at = matches!(
            self.known_applied(types[1])?,
            Some((Known::Former { memory: Some(Memory::Pointer), .. }, ref given))
                if given.len() == 1 && self.same(given[0], own[0])?
        );
        let content = matches!(
            self.known_applied(types[2])?,
            Some((Known::Content, ref given)) if given.len() == 1 && self.same(given[0], own[0])?
        );
        let family = match memory {
            Some(Memory::Shell) => self.is_family_type(types[6])?,
            _ => true,
        };
        Ok(at
            && content
            && family
            && self.known_head(types[3])? == Some(Known::Part)
            && matches!(
                self.weak_head(result)?,
                Value::Sort(Some(luminus_terms::Class::Tracked), _)
            ))
    }

    /// Whether a member is a declared former that gives a sort, of the
    /// shape its row of the backend's table reads. O(the binders).
    fn is_table_former(&mut self, global: Global, table: Option<Table>) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let mut type_ = self.state.type_by_rule(&self.work, global)?;
        let mut binders = Vec::new();
        if matches!(self.weak_head(type_)?, Value::FunctionType(_)) {
            let mut telescope = self.telescope(type_)?;
            while telescope.given() < telescope.count() {
                binders.push(self.parameter(&telescope)?);
                self.bind(&mut telescope)?;
            }
            type_ = self.result(&telescope)?;
        }
        if !matches!(self.weak_head(type_)?, Value::Sort(..)) {
            return Ok(false);
        }
        match table {
            Some(table) => self.is_in_table(global, table, &binders),
            None => Ok(true),
        }
    }

    /// Whether a type is a `type` of two constructors, the first of no
    /// field and the second of one `Natural`: the bound of a mask.
    pub(crate) fn is_bound(&mut self, type_: Value) -> Rule<bool> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(false);
        };
        let node = self.state.region.rigids[rigid.0];
        if !matches!(
            self.state
                .declaration(&self.work, node.global(), Part::Kind),
            Some(Declaration::Former { .. })
        ) {
            return Ok(false);
        }
        let constructors = self.state.constructor_mentions(&self.work, node.mention);
        let [above, at] = constructors[..] else {
            return Ok(false);
        };
        let (above, _) = self.fields_of(node, above)?;
        if above.is_some_and(|telescope| telescope.given() < telescope.count()) {
            return Ok(false);
        }
        let (Some(mut at), _) = self.fields_of(node, at)? else {
            return Ok(false);
        };
        if at.count() - at.given() != 1 {
            return Ok(false);
        }
        let field = self.parameter(&at)?;
        let natural = self.known_head(field)? == Some(Known::Natural);
        self.bind(&mut at)?;
        Ok(natural)
    }

    /// Whether a member is a declared function of a type and a value of
    /// it to `natural`. O(1).
    fn is_nodes(&mut self, global: Global, natural: Global) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Some((types, variables, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        if !matches!(self.weak_head(types[0])?, Value::Sort(..))
            || !self.same(types[1], variables[0])?
        {
            return Ok(false);
        }
        Ok(match self.weak_head(result)? {
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                node.arguments.is_none() && self.state.same_global(node.global(), natural)
            }
            _ => false,
        })
    }

    /// Whether a member is a declared function of one type to `natural`.
    /// O(1).
    fn is_depth(&mut self, global: Global, natural: Global) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Some((types, _, result)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        if !matches!(self.weak_head(types[0])?, Value::Sort(..)) {
            return Ok(false);
        }
        Ok(match self.weak_head(result)? {
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                node.arguments.is_none() && self.state.same_global(node.global(), natural)
            }
            _ => false,
        })
    }

    /// Whether a member is the former of a judgment read off a type: of
    /// one type to a sort, declared, or for `NoSize` and `Plain` defined.
    /// What the definition states is what the judgment is trusted to
    /// prove (`model/README.md`). O(1).
    fn reads_a_property(&mut self, global: Global, judgment: Judgment) -> Rule<bool> {
        // `NoSize` and `Plain` are definitions the judgment proves, read by
        // their bodies where nothing asks the judgment; the others are
        // names that only the judgment proves.
        let defined = matches!(judgment, Judgment::NoSize | Judgment::Plain);
        let external = matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        );
        if judgment == Judgment::Depth || external == defined {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Some((types, _, result)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        Ok(matches!(self.weak_head(types[0])?, Value::Sort(..))
            && matches!(self.weak_head(result)?, Value::Sort(..)))
    }

    /// Whether the binders of a declared former are those its row of the
    /// backend's table reads: none for a byte, a type for an address and
    /// for `Unaligned`, a type and a `Natural` for an array, a precision
    /// of two constructors of no field for a float, and for a vector a
    /// `Sign`, a `Width` and the lanes, of the type `count` reads.
    fn is_in_table(&mut self, former: Global, table: Table, binders: &[Value]) -> Rule<bool> {
        Ok(match (table, binders) {
            (Table::Byte, []) => true,
            (Table::Address | Table::Unaligned, [of]) => {
                matches!(self.weak_head(*of)?, Value::Sort(..))
            }
            (Table::Array, [of, count]) => {
                matches!(self.weak_head(*of)?, Value::Sort(..))
                    && self.known_head(*count)? == Some(Known::Natural)
            }
            (Table::Float, [precision]) => match self.weak_head(*precision)? {
                Value::Rigid(rigid) => {
                    let former = self.state.region.rigids[rigid.0].global();
                    self.has_fields(former, &[0, 0])?
                }
                _ => false,
            },
            (Table::Vector { count }, [sign, width, lanes]) => {
                let count = self.companion(former, count)?;
                self.known_head(*sign)? == Some(Known::Sign)
                    && self.known_head(*width)? == Some(Known::Width)
                    && self.is_lane_count(count, *lanes)?
            }
            _ => false,
        })
    }

    /// Whether a member is a definition of one binder of the type `lanes`
    /// to a `Natural`: the count of the lanes of a vector, which the
    /// layout reads by computing it, so no place of a constructor means
    /// a count. O(1).
    fn is_lane_count(&mut self, count: Global, lanes: Value) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, count, Part::Kind),
            Some(Declaration::Definition { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, count)?;
        let Some((types, _, result)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        Ok(self.same(types[0], lanes)? && self.known_head(result)? == Some(Known::Natural))
    }

    /// `lane`: a declared function whose last two binders are a vector and
    /// a `Natural`, to a `Natural`. O(the binders).
    fn is_lane(&mut self, global: Global) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        if !matches!(self.weak_head(type_)?, Value::FunctionType(_)) {
            return Ok(false);
        }
        let mut telescope = self.telescope(type_)?;
        let mut types = Vec::new();
        while telescope.given() < telescope.count() {
            types.push(self.parameter(&telescope)?);
            self.bind(&mut telescope)?;
        }
        let result = self.result(&telescope)?;
        let [.., vector, index] = types[..] else {
            return Ok(false);
        };
        Ok(self.is_vector_type(vector)?
            && self.known_head(index)? == Some(Known::Natural)
            && self.known_head(result)? == Some(Known::Natural))
    }

    /// What a vector literal is written with: a declared function whose
    /// result is a tuple whose first field is a vector. O(the binders).
    fn is_vector_literal(&mut self, global: Global) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        if !matches!(self.weak_head(type_)?, Value::FunctionType(_)) {
            return Ok(false);
        }
        let mut telescope = self.telescope(type_)?;
        while telescope.given() < telescope.count() {
            self.bind(&mut telescope)?;
        }
        let result = self.result(&telescope)?;
        let Value::TupleType(closure) = self.weak_head(result)? else {
            return Ok(false);
        };
        let fields = self.telescope_of(closure)?;
        if fields.count() == 0 {
            return Ok(false);
        }
        let first = self.parameter(&fields)?;
        Ok(self.is_vector_type(first)?)
    }

    /// Whether a type is `Vector(sign, width, lanes)` of a former the
    /// table lays out as a vector.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn is_vector_type(&mut self, type_: Value) -> Result<bool, Wrong> {
        Ok(matches!(
            self.known_head(type_)?,
            Some(Known::Former {
                table: Some(Table::Vector { .. }),
                ..
            })
        ))
    }

    /// `rep`: a declared function of a type and a value of it. What it
    /// gives is checked where it is given: each word is compared with
    /// the type `rep` states (`rep.rs`).
    fn is_rep(&mut self, global: Global) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Some((types, variables, _)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        Ok(matches!(self.weak_head(types[0])?, Value::Sort(..))
            && self.same(types[1], variables[0])?)
    }

    /// A word of `rep`: a definition of the binders its kind is given,
    /// the type and the cells of an array, the sign, the width and an
    /// integer, or the type and an address. Its result is compared with
    /// the type `rep` states where it is given (`rep.rs`).
    fn is_rep_word(&mut self, global: Global, word: luminus_terms::RepWord) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Body),
            Some(Declaration::Definition { .. })
        ) {
            return Ok(false);
        }
        let count = match word {
            luminus_terms::RepWord::Integer => 3,
            luminus_terms::RepWord::Cells | luminus_terms::RepWord::Address => 2,
        };
        let type_ = self.state.type_by_rule(&self.work, global)?;
        Ok(self.opened_binders(type_, count)?.is_some())
    }

    /// `layout`: a declared function of one type to `Layout`, a `type` of
    /// no binder whose constructors hold, in order, what
    /// `language/memory.md` says (`layout.rs`), with a kind of scalar of
    /// four constructors, the first holding a flag of two of no field.
    fn is_layout(&mut self, global: Global) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Some((types, _, result)) = self.opened_binders(type_, 1)? else {
            return Ok(false);
        };
        if !matches!(self.weak_head(types[0])?, Value::Sort(..)) {
            return Ok(false);
        }
        let Value::Rigid(rigid) = self.weak_head(result)? else {
            return Ok(false);
        };
        let layout = self.state.region.rigids[rigid.0];
        if layout.arguments.is_some() {
            return Ok(false);
        }
        let layout = layout.global();
        let shapes = LayoutNode::<Value>::SHAPES;
        let Some((_, 0)) = self.former_type(layout)? else {
            return Ok(false);
        };
        let constructors = self.constructor_types(layout)?;
        if constructors.len() != shapes.len() {
            return Ok(false);
        }
        for (constructor, shape) in constructors.into_iter().zip(shapes) {
            if shape.is_empty() {
                if !self.is_bare(constructor, layout)? {
                    return Ok(false);
                }
                continue;
            }
            let Some((fields, _, result)) = self.opened_binders(constructor, shape.len() as u32)?
            else {
                return Ok(false);
            };
            if !self.is_bare(result, layout)? {
                return Ok(false);
            }
            for (field, kind) in fields.into_iter().zip(shape.iter()) {
                let holds = match kind {
                    LayoutField::Itself => self.is_bare(field, layout)?,
                    LayoutField::Number => self.known_head(field)? == Some(Known::Natural),
                    LayoutField::Scalar => self.is_scalar_kind(field)?,
                };
                if !holds {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// The kind of a scalar: a `type` of no binder and four constructors,
    /// a number by a flag of two constructors of no field, a byte, an
    /// address and code.
    fn is_scalar_kind(&mut self, type_: Value) -> Rule<bool> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(false);
        };
        let node = self.state.region.rigids[rigid.0];
        if node.arguments.is_some() {
            return Ok(false);
        }
        let kind = node.global();
        let counts: Vec<u32> = ScalarKind::<Value>::SHAPES
            .iter()
            .map(|shape| shape.len() as u32)
            .collect();
        if !self.has_fields(kind, &counts)? {
            return Ok(false);
        }
        let number = self.constructor_types(kind)?[0];
        let Some((fields, _, _)) = self.opened_binders(number, 1)? else {
            return Ok(false);
        };
        match self.weak_head(fields[0])? {
            Value::Rigid(flag) => {
                let flag = self.state.region.rigids[flag.0];
                Ok(flag.arguments.is_none() && self.has_fields(flag.global(), &[0, 0])?)
            }
            _ => Ok(false),
        }
    }

    /// Whether a `type` of no binder has one constructor for each count
    /// given, each of as many fields, its result the type alone.
    fn has_fields(&mut self, former: Global, fields: &[u32]) -> Rule<bool> {
        let Some((_, 0)) = self.former_type(former)? else {
            return Ok(false);
        };
        let constructors = self.constructor_types(former)?;
        if constructors.len() != fields.len() {
            return Ok(false);
        }
        for (constructor, &fields) in constructors.into_iter().zip(fields) {
            let result = if fields == 0 {
                constructor
            } else {
                match self.opened_binders(constructor, fields)? {
                    Some((_, _, result)) => result,
                    None => return Ok(false),
                }
            };
            if !self.is_bare(result, former)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether a type is `Float(precision)` of a former the table lays
    /// out as a float.
    fn is_float_type(&mut self, type_: Value) -> Result<bool, Wrong> {
        Ok(matches!(
            self.known_head(type_)?,
            Some(Known::Former {
                table: Some(Table::Float),
                ..
            })
        ))
    }

    /// `from_bits`: a declared function of a precision and an integer
    /// type to a tuple of a float and a proof.
    fn is_from_bits(&mut self, global: Global) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Some((types, _, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        if !matches!(self.known_head(types[1])?, Some(Known::FixedInteger { .. })) {
            return Ok(false);
        }
        let Value::TupleType(closure) = self.weak_head(result)? else {
            return Ok(false);
        };
        let telescope = self.telescope_of(closure)?;
        if telescope.count() != 2 {
            return Ok(false);
        }
        let float = self.parameter(&telescope)?;
        Ok(self.is_float_type(float)?)
    }

    /// `bits_of`: a declared function of a precision and a float to the
    /// `Natural`.
    fn is_bits_of(&mut self, global: Global) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Some((types, _, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        Ok(self.is_float_type(types[1])? && self.known_head(result)? == Some(Known::Natural))
    }

    /// An allocator: a declared function whose result is a tuple whose
    /// last field is of a `type` of no binder but one, of two
    /// constructors, the first of no field and the second of one.
    /// Whether a member has the shape of a static address: a declared
    /// function that runs, of at least one binder, each a key or chosen
    /// at compile time, so its value is fixed when the program is built.
    /// O(the binders).
    fn is_static_address(&mut self, global: Global) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Value::FunctionType(closure) = self.weak_head(type_)? else {
            return Ok(false);
        };
        let node = self.state.region.closures[closure.0];
        if self.kind_read(node)? != luminus_terms::Kind::Runs {
            return Ok(false);
        }
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() == 0 {
            return Ok(false);
        }
        while telescope.given() < telescope.count() {
            let key = self.next_binder(&telescope)?.constant;
            let type_ = self.parameter(&telescope)?;
            if !key && !self.chosen_at_compile_time(type_)? {
                return Ok(false);
            }
            self.bind(&mut telescope)?;
        }
        Ok(true)
    }

    /// Whether a member stated to make an address at a constant offset
    /// from another, or one seen at another type, is a declared function
    /// of `binders` binders whose result is a `Pointer`: the step of an
    /// address reads its arguments by their places (`cells.rs`,
    /// `address_step`).
    fn is_address_at_offset(&mut self, global: Global, binders: u32) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        if !matches!(self.weak_head(type_)?, Value::FunctionType(_)) {
            return Ok(false);
        }
        let mut telescope = self.telescope(type_)?;
        if telescope.count() != binders {
            return Ok(false);
        }
        while telescope.given() < telescope.count() {
            self.bind(&mut telescope)?;
        }
        let result = self.result(&telescope)?;
        Ok(matches!(
            self.known_head(result)?,
            Some(Known::Former {
                memory: Some(luminus_terms::Memory::Pointer),
                ..
            })
        ))
    }

    /// Whether a member stated `outer` is a declared function of a type
    /// `F`, two `Pointer(F)` and one more binder, to a `Pointer(F)`.
    fn is_outer(&mut self, global: Global) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Some((types, variables, result)) = self.opened_binders(type_, 4)? else {
            return Ok(false);
        };
        let pointer = |check: &mut Self, type_| -> Rule<bool> {
            let Value::Rigid(rigid) = check.weak_head(type_)? else {
                return Ok(false);
            };
            let node = check.state.region.rigids[rigid.0];
            let Some(arguments) = node.arguments.filter(|arguments| arguments.count == 1) else {
                return Ok(false);
            };
            let pointed = check
                .state
                .region
                .value(arguments.start)
                .ok_or(Wrong::Malformed)?;
            Ok(matches!(
                check.known_name(node.global()),
                Some(Known::Former {
                    memory: Some(luminus_terms::Memory::Pointer),
                    ..
                })
            ) && check.same(pointed, variables[0])?)
        };
        Ok(pointer(self, types[1])? && pointer(self, types[2])? && pointer(self, result)?)
    }

    /// Whether a member stated `pack` (`packs`) or `unpack` of the former
    /// `unaligned` is a declared function of a type `T` and a value of
    /// `T` to `Unaligned(T)`, or of `Unaligned(T)` to `T`.
    fn is_packing(&mut self, global: Global, unaligned: Global, packs: bool) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let type_ = self.state.type_by_rule(&self.work, global)?;
        let Some((types, variables, result)) = self.opened_binders(type_, 2)? else {
            return Ok(false);
        };
        let (plain, aligned_one) = if packs {
            (types[1], result)
        } else {
            (result, types[1])
        };
        let Value::Rigid(rigid) = self.weak_head(aligned_one)? else {
            return Ok(false);
        };
        let node = self.state.region.rigids[rigid.0];
        let Some(arguments) = node.arguments.filter(|arguments| arguments.count == 1) else {
            return Ok(false);
        };
        let of = self
            .state
            .region
            .value(arguments.start)
            .ok_or(Wrong::Malformed)?;
        Ok(self.state.same_global(node.global(), unaligned)
            && self.same(of, variables[0])?
            && self.same(plain, variables[0])?)
    }

    fn is_allocator(&mut self, global: Global) -> Rule<bool> {
        if !matches!(
            self.state.declaration(&self.work, global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        let mut type_ = self.state.type_by_rule(&self.work, global)?;
        if matches!(self.weak_head(type_)?, Value::FunctionType(_)) {
            let mut telescope = self.telescope(type_)?;
            while telescope.given() < telescope.count() {
                self.bind(&mut telescope)?;
            }
            type_ = self.result(&telescope)?;
        }
        let Value::TupleType(closure) = self.weak_head(type_)? else {
            return Ok(false);
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() == 0 {
            return Ok(false);
        }
        while telescope.given() + 1 < telescope.count() {
            self.bind(&mut telescope)?;
        }
        let made = self.parameter(&telescope)?;
        let Value::Rigid(rigid) = self.weak_head(made)? else {
            return Ok(false);
        };
        let former = self.state.region.rigids[rigid.0].global();
        let Some((_, 1)) = self.former_type(former)? else {
            return Ok(false);
        };
        let constructors = self.constructor_types(former)?;
        let [none, some] = constructors[..] else {
            return Ok(false);
        };
        // Each constructor is read with the parameter: `None` of it
        // alone, `Some` of it and of one field.
        Ok(self.opened_binders(none, 1)?.is_some() && self.opened_binders(some, 2)?.is_some())
    }
}

/// Whether a former of the table states its cells where it is the
/// `Array`, and only there.
fn cells_stated(table: Option<luminus_terms::Table>, given: bool) -> bool {
    given == (table == Some(luminus_terms::Table::Array))
}

/// Whether a known name states the cells of an array.
fn cells_given(known: Known) -> bool {
    matches!(known, Known::Former { cells: Some(_), .. })
}
