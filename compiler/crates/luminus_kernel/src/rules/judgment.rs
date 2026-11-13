//! A judgment read off a type (`language/proofs.md`, `Splits`,
//! `Objective`, Depth): whether every part of a type has a property,
//! `Objective`, `Splits` or `Capturable`, and the bounds of a mask it
//! reaches, which `depth` is the largest of (`reach`). One text, which an
//! elaborator runs to search and the kernel runs to check a decided hole
//! (`decided.rs`, `reading.rs`).
//!
//! The reach reads the same parts with no facts: a proposition, a sort
//! and a function type that runs reach nothing; an erased or tracked
//! function type what its binders and its result reach; a declared
//! former what its arguments that are types reach, or as the block
//! states it (a `Mask` its bound, an `Invariant` nothing, a `Trade` its
//! sides and its number); a part nothing computes `depth` of itself. A
//! `type` met again at the same parameters adds nothing, and at other
//! parameters is read again.
//!
//! Each part of the type is asked of the facts first, the whole type
//! first of all: a fact that holds at a part decides it before the rules
//! look at it. Then by its head:
//!
//! - a type of sort `proposition` holds for `Objective` and `Capturable`,
//!   with no look inside (rule 4 of Rules); a sort, a function type and
//!   a row type hold;
//! - a tuple type and a `type` hold where every field of every
//!   constructor does, erased ones too, each read under a new variable
//!   for the fields before it;
//! - a declared former is read as the block states it (`Known::Former`),
//!   and otherwise by its class: for `Objective` one of class `ghost` or
//!   `free` holds and any other not; for `Splits` one of class `tracked`
//!   does not and any other does; for `Capturable` one of class
//!   `tracked` holds and any other is read as for `Objective`;
//! - a `match` that waits holds where each branch does;
//! - a variable, an application of one, a projection and a call that does
//!   not reduce hold only by a fact, but for `Splits` one whose sort is
//!   `free Type` or `ghost Type`.
//!
//! **Coinduction.** A `type` met again inside its own reading at
//! parameters that convert holds, and so does one read to its end before
//! in the same walk; a `match` met again inside one of its branches on
//! the same terms holds. This is Rust's auto traits (`rustc_next_trait_solver`,
//! `assembly/structural_traits.rs`, `instantiate_constituent_tys_for_auto_trait`,
//! and the coinductive cycles of `search_graph/mod.rs`): a type has the
//! property where each of its parts has it, the greatest fixed point. It
//! is sound because the property implies no other fact (rust-lang/rust
//! #29859 is the unsound case, a trait with a supertrait), and a former
//! the block states replaces the reading by fields, as an explicit impl
//! does. A walk is one conjunction, so what it found while assuming a
//! type around it holds is kept for the rest of the walk: were that type
//! not to hold, the walk fails anyway. A `type` met again whose
//! arguments differ only in which fields of the walk they name, each made
//! at the same field of the same constructor as the one before, is the
//! same statement over that field: the two are compared with the later
//! variables defined as the earlier ones, one to one (`renamed_alike`).
//! A `type` met at other parameters is read again where it stands; a
//! chain that does not end stops at the bound of the stack (`Bound`,
//! which only refuses).
//!
//! **The facts** are whoever runs the walk's: the kernel's are the types
//! of the hypotheses of the decided term, each `J(X)` holding at a part
//! that converts with `X`; an elaborator's are those of its scope, and it
//! keeps the instance of each it used for the term.
//!
//! Time: one visit of each part, each `type` at given parameters read
//! once, each part asked of the facts by one comparison for each fact.
//! Space: the `type`s and `match`es being read and read to their end.

use luminus_terms::{Class, Declaration, Judged, Kind, Known, Reach};

use crate::rules::check::Check;
use crate::rules::evaluate::Arm;
use crate::rules::run::{Part, Refusal, Run, Wrong};
use crate::rules::value::{Arguments, ClosureNode, Elimination, Global, Local, RigidNode, Value};

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// A judgment the checker reads off a type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Judgment {
    /// `Objective(P)`: a `P` does not depend on what a thread has seen.
    Objective,
    /// `Splits(T)`: every token a `T` holds has a part.
    Splits,
    /// `Capturable(P)`: a `P` is objective held at `ghost`.
    Capturable,
    /// The bounds of a mask a type reaches (`language/proofs.md`, Depth),
    /// which `depth` is the largest of: asked by `reach`, never a goal.
    Depth,
}

impl Judgment {
    /// The judgment a known name is the former of.
    #[must_use]
    pub fn of(known: Known) -> Option<Self> {
        match known {
            Known::Objective => Some(Self::Objective),
            Known::Splits => Some(Self::Splits),
            Known::Capturable => Some(Self::Capturable),
            _ => None,
        }
    }

    /// Whether a fact of the judgment `fact` answers for this one: its
    /// own, and `Objective` for `Capturable`.
    #[must_use]
    pub fn answered_by(self, fact: Self) -> bool {
        self == fact || (self == Self::Capturable && fact == Self::Objective)
    }

    /// Whether a declared type of a class has the property, where the
    /// block states nothing else of its former.
    fn of_class(self, class: Option<Class>) -> bool {
        match (self, class) {
            (Self::Capturable, Some(Class::Tracked)) => true,
            (Self::Objective | Self::Capturable, class) => {
                matches!(class, Some(Class::Ghost | Class::Free | Class::Proposition))
            }
            (Self::Splits, class) => class != Some(Class::Tracked),
            (Self::Depth, _) => true,
        }
    }
}

/// A goal of a judgment: the judgment, and the type it is asked of.
pub type Asked<U> = (Judgment, Value<U>);

/// The facts of whoever runs the walk: whether one holds of a part.
pub type JudgedFacts<'f, 's, R> =
    dyn FnMut(&mut Check<'s, R>, Value<<R as Run<'s>>::Unknown>) -> Rule<'s, bool, R> + 'f;

/// A bound of a mask a type reaches.
#[derive(Clone, Copy, Debug)]
pub enum Bound<U> {
    /// A `Natural`: the bound of a mask at `.At(b)`, or that of a
    /// `Trade`.
    Number(Value<U>),
    /// What a part nothing computes reaches: `depth` of that part.
    Part(Value<U>),
    /// A mask at `.Top`, above every level.
    Top,
}

/// Where a field is: the former, the number of its constructor, and the
/// number of the field.
type FieldPlace = (Global, u32, u32);

/// A variable the walk made, and the one made before at its field that
/// it stands for.
type Renamed<U> = (Local<U>, Value<U>);

/// What a walk keeps while it reads.
struct Walk<U> {
    /// The `type`s being read or read to their end, with their
    /// arguments and how many variables the walk had made when each was
    /// met: either holds where it is met again.
    formers: Vec<(Global, Option<Arguments>, usize)>,
    /// The `match`es being read or read to their end.
    matches: Vec<ClosureNode>,
    /// The bounds reached, in the order of the type, for `Depth`.
    bounds: Vec<Bound<U>>,
    /// The variables the walk made for binders and fields inside the
    /// type, each with its place where it is a field of a constructor.
    inside: Vec<(Value<U>, Option<FieldPlace>)>,
}

impl<U> Default for Walk<U> {
    fn default() -> Self {
        Self {
            formers: Vec::new(),
            matches: Vec::new(),
            bounds: Vec::new(),
            inside: Vec::new(),
        }
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The judgment of a goal: `J(X)` with `J` a known name of a
    /// judgment, and `X`. None for any other type.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn judgment_goal(
        &mut self,
        goal: Value<R::Unknown>,
    ) -> Result<Option<Asked<R::Unknown>>, Wrong> {
        let Value::Rigid(rigid) = self.weak_head(goal)? else {
            return Ok(None);
        };
        let node = self.state.region.rigids[rigid.0];
        let Some(judgment) = self.known_name(node.global()).and_then(Judgment::of) else {
            return Ok(None);
        };
        let Some(arguments) = node.arguments.filter(|arguments| arguments.count == 1) else {
            return Ok(None);
        };
        let part = self
            .state
            .region
            .value(arguments.start)
            .ok_or(Wrong::Malformed)?;
        Ok(Some((judgment, part)))
    }

    /// Whether `type_` has the property `judgment` under the facts:
    /// none where it does, and otherwise the first part that does not.
    ///
    /// # Errors
    ///
    /// The unknown a part waits on, `NotAType` for what is no type, and
    /// the bound of the check.
    pub fn judge_type(
        &mut self,
        judgment: Judgment,
        type_: Value<R::Unknown>,
        facts: &mut JudgedFacts<'_, 's, R>,
    ) -> Rule<'s, Option<Value<R::Unknown>>, R> {
        let mut walk = Walk::default();
        self.judge_part(judgment, type_, facts, &mut walk)
    }

    /// The bounds of a mask a type reaches, in the order of the type
    /// (`language/proofs.md`, Depth); none where one of them names a
    /// binder inside the type, so that `depth` of it is an atom.
    ///
    /// # Errors
    ///
    /// The unknown a part waits on, `NotAType` for what is no type, and
    /// the bound of the check.
    pub fn reach(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Rule<'s, Option<Vec<Bound<R::Unknown>>>, R> {
        let mut walk = Walk::default();
        let mut none = |_: &mut Self, _: Value<R::Unknown>| Ok(false);
        self.judge_part(Judgment::Depth, type_, &mut none, &mut walk)?;
        for bound in &walk.bounds {
            let (Bound::Number(value) | Bound::Part(value)) = bound else {
                continue;
            };
            for &(inside, _) in &walk.inside {
                if let Value::Local(local) = inside
                    && self.names_local(*value, local)?
                {
                    return Ok(None);
                }
            }
        }
        Ok(Some(walk.bounds))
    }

    fn judge_part(
        &mut self,
        judgment: Judgment,
        type_: Value<R::Unknown>,
        facts: &mut JudgedFacts<'_, 's, R>,
        walk: &mut Walk<R::Unknown>,
    ) -> Rule<'s, Option<Value<R::Unknown>>, R> {
        self.nested(|check| {
            let type_ = check.weak_head(type_)?;
            if let Some(unknown) = check.state.flexible(type_) {
                return Err(Refusal::Stuck(unknown));
            }
            if judgment != Judgment::Depth && facts(check, type_)? {
                return Ok(None);
            }
            check.judge_head(judgment, type_, facts, walk)
        })
    }

    fn judge_head(
        &mut self,
        judgment: Judgment,
        type_: Value<R::Unknown>,
        facts: &mut JudgedFacts<'_, 's, R>,
        walk: &mut Walk<R::Unknown>,
    ) -> Rule<'s, Option<Value<R::Unknown>>, R> {
        let holds = Ok(None);
        let fails = Ok(Some(type_));
        match type_ {
            // A function type that runs holds no token; an erased or a
            // tracked one reaches what its binders and its result reach.
            Value::FunctionType(closure) if judgment == Judgment::Depth => {
                let node = self.state.region.closures[closure.0];
                if self.kind_read(node)? == Kind::Runs {
                    return holds;
                }
                let mut telescope = self.telescope_of(closure)?;
                while telescope.given() < telescope.count() {
                    let binder = self.parameter(&telescope)?;
                    self.judge_part(judgment, binder, facts, walk)?;
                    let variable = self.state.region.local(binder);
                    walk.inside.push((variable, None));
                    self.give(&mut telescope, variable)?;
                }
                let result = self.result(&telescope)?;
                self.judge_part(judgment, result, facts, walk)
            }
            Value::Sort(..) | Value::FunctionType(_) | Value::Over(_) => holds,
            Value::TupleType(closure) => {
                let telescope = self.telescope_of(closure)?;
                self.judge_fields(judgment, telescope, None, facts, walk)
            }
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                match self.state.declaration(&self.run, node.global(), Part::Kind) {
                    Some(Declaration::Former { .. }) => {
                        // Of sort `proposition` as its declaration states:
                        // its class by its fields is no question here.
                        if judgment != Judgment::Splits
                            && self.stated_class(node)? == Some(Class::Proposition)
                        {
                            return holds;
                        }
                        self.judge_fields_of_type(judgment, node, facts, walk)
                    }
                    Some(Declaration::External { .. }) => {
                        self.judge_declared(judgment, type_, node, facts, walk)
                    }
                    _ => Err(self.refuse(type_, Wrong::NotAType)),
                }
            }
            Value::Neutral(neutral)
                if matches!(
                    self.state.region.neutrals[neutral.0].elimination,
                    Some(Elimination::Match(_))
                ) =>
            {
                if judgment != Judgment::Splits && self.waiting_proposition(type_)? {
                    return holds;
                }
                self.judge_match(judgment, type_, facts, walk)
            }
            Value::Local(_) | Value::Neutral(_) => {
                let sort = self.type_of_waiting(type_)?;
                let class = match sort {
                    Some(sort) => match self.weak_head(sort)? {
                        Value::Sort(class, _) => class,
                        other => return Err(self.refuse(other, Wrong::NotAType)),
                    },
                    None => return Err(self.refuse(type_, Wrong::NotAType)),
                };
                let by_sort = match judgment {
                    Judgment::Objective | Judgment::Capturable => class == Some(Class::Proposition),
                    Judgment::Splits => {
                        matches!(class, Some(Class::Free | Class::Ghost | Class::Proposition))
                    }
                    // A part nothing computes reaches `depth` of itself.
                    Judgment::Depth => {
                        if class != Some(Class::Proposition) {
                            walk.bounds.push(Bound::Part(type_));
                        }
                        true
                    }
                };
                if by_sort { holds } else { fails }
            }
            other => Err(self.refuse(other, Wrong::NotAType)),
        }
    }

    /// Whether a type that waits is of sort `proposition`.
    fn waiting_proposition(&mut self, type_: Value<R::Unknown>) -> Rule<'s, bool, R> {
        match self.class_of(type_) {
            Ok(class) => Ok(class.proposition),
            Err(Refusal::Stuck(_)) => Ok(false),
            Err(wrong) => Err(wrong),
        }
    }

    /// Each field a telescope has left, under a new variable for those
    /// before it.
    fn judge_fields(
        &mut self,
        judgment: Judgment,
        mut telescope: crate::rules::typing::Telescope,
        of: Option<(Global, u32)>,
        facts: &mut JudgedFacts<'_, 's, R>,
        walk: &mut Walk<R::Unknown>,
    ) -> Rule<'s, Option<Value<R::Unknown>>, R> {
        let mut number = 0;
        while telescope.given() < telescope.count() {
            let field = self.parameter(&telescope)?;
            if let Some(part) = self.judge_part(judgment, field, facts, walk)? {
                return Ok(Some(part));
            }
            let variable = self.state.region.local(field);
            let place = of.map(|(former, constructor)| (former, constructor, number));
            walk.inside.push((variable, place));
            number += 1;
            self.give(&mut telescope, variable)?;
        }
        Ok(None)
    }

    /// A `type` at its arguments: every field of every constructor, the
    /// `type` met again at parameters that convert holding.
    fn judge_fields_of_type(
        &mut self,
        judgment: Judgment,
        node: RigidNode,
        facts: &mut JudgedFacts<'_, 's, R>,
        walk: &mut Walk<R::Unknown>,
    ) -> Rule<'s, Option<Value<R::Unknown>>, R> {
        let parameters = self.state.parameters(&self.run, node.global())?;
        for at in 0..walk.formers.len() {
            let (global, arguments, opened) = walk.formers[at];
            if self.state.same_global(global, node.global())
                && (self.renamed_alike(arguments, node, parameters, opened, walk)?
                    || self.met_again(judgment, arguments, node, parameters, facts, walk)?)
            {
                return Ok(None);
            }
        }
        walk.formers
            .push((node.global(), node.arguments, walk.inside.len()));
        let constructors = self.state.constructor_mentions(&self.run, node.mention);
        for (number, &constructor) in constructors.iter().enumerate() {
            let of = Some((node.global(), number as u32));
            if let (Some(telescope), _) = self.fields_of(node, constructor)?
                && let Some(part) = self.judge_fields(judgment, telescope, of, facts, walk)?
            {
                return Ok(Some(part));
            }
        }
        Ok(None)
    }

    /// Whether a `type` met at `node` is the one met before at `before`:
    /// at each parameter the two arguments convert, or the parameter is
    /// a type and the judgment holds of the argument met now. A field
    /// reads a type it is given only as a part of a type (rule 3 of
    /// Rules: no rule takes a type apart), so the judgment of the `type`
    /// follows from that of each such argument and goes up with it: an
    /// argument that has the property gives the `type` it whatever the
    /// argument before had. So `Nest(T)` holding a `Nest((T, T))` is read
    /// once. A judgment of the argument that fails leaves nothing kept.
    fn met_again(
        &mut self,
        judgment: Judgment,
        before: Option<Arguments>,
        node: RigidNode,
        parameters: u32,
        facts: &mut JudgedFacts<'_, 's, R>,
        walk: &mut Walk<R::Unknown>,
    ) -> Rule<'s, bool, R> {
        if self.same_arguments(before, node.arguments, parameters)? {
            return Ok(true);
        }
        // A reach is read again at other parameters.
        if judgment == Judgment::Depth {
            return Ok(false);
        }
        let (before, now) = (
            before.unwrap_or(Arguments::NONE),
            node.arguments.unwrap_or(Arguments::NONE),
        );
        if before.count.min(parameters) != now.count.min(parameters) {
            return Ok(false);
        }
        let declared = self.state.declared_type(&self.run, node.mention)?;
        let mut telescope = self.telescope(declared)?;
        for position in 0..now.count.min(parameters) {
            let binder = self.parameter(&telescope)?;
            let one = self.state.region.value(before.start + position);
            let other = self.state.region.value(now.start + position);
            let (one, other) = (one.ok_or(Wrong::Malformed)?, other.ok_or(Wrong::Malformed)?);
            if self.convert(one, other)? != crate::rules::run::Conversion::Equal {
                if !matches!(self.weak_head(binder)?, Value::Sort(..)) {
                    return Ok(false);
                }
                let kept = (walk.formers.len(), walk.matches.len());
                if self.judge_part(judgment, other, facts, walk)?.is_some() {
                    walk.formers.truncate(kept.0);
                    walk.matches.truncate(kept.1);
                    return Ok(false);
                }
            }
            self.give(&mut telescope, other)?;
        }
        Ok(true)
    }

    /// Whether a `type` met at `node` is the one met before at `before`
    /// but for which variables of the walk its arguments name: each
    /// variable made since, a field of a constructor, renamed to the one
    /// made before it at the same field, the two of one type and the
    /// renaming one to one on what is met now. Both are then one
    /// statement over a field, read once (`language/proofs.md`, Depth:
    /// "where its parameters differ only in which binders inside the type
    /// they name"). O(the variables made since, and the arguments).
    fn renamed_alike(
        &mut self,
        before: Option<Arguments>,
        node: RigidNode,
        parameters: u32,
        opened: usize,
        walk: &Walk<R::Unknown>,
    ) -> Rule<'s, bool, R> {
        let now = node.arguments.unwrap_or(Arguments::NONE);
        let mut arguments = Vec::with_capacity(now.count.min(parameters) as usize);
        for position in 0..now.count.min(parameters) {
            let argument = self.state.region.value(now.start + position);
            arguments.push(argument.ok_or(Wrong::Malformed)?);
        }
        // The variables made since that what is met now names, each with
        // the one made before at the same field.
        let mut renamed: Vec<Renamed<R::Unknown>> = Vec::new();
        for &(variable, place) in &walk.inside[opened.min(walk.inside.len())..] {
            let (Value::Local(local), Some(place)) = (variable, place) else {
                continue;
            };
            let mut named = false;
            for &argument in &arguments {
                named |= self.names_local(argument, local)?;
            }
            if !named {
                continue;
            }
            let Some(&(earlier, _)) = walk.inside[..opened.min(walk.inside.len())]
                .iter()
                .rev()
                .find(|(_, at)| {
                    at.is_some_and(|(former, constructor, field)| {
                        (constructor, field) == (place.1, place.2)
                            && self.state.same_global(former, place.0)
                    })
                })
            else {
                return Ok(false);
            };
            if renamed.iter().any(|&(_, to)| to == earlier) {
                return Ok(false);
            }
            renamed.push((local, earlier));
        }
        if renamed.is_empty() {
            return Ok(false);
        }
        // One to one: what is met now names none of the variables the
        // renaming gives.
        for &(_, earlier) in &renamed {
            let Value::Local(earlier) = earlier else {
                return Ok(false);
            };
            for &argument in &arguments {
                if self.names_local(argument, earlier)? {
                    return Ok(false);
                }
            }
        }
        let outer = self.state.region.refined();
        for &(local, earlier) in &renamed {
            self.state.region.refine(local, earlier);
        }
        let alike = (|| {
            for &(local, earlier) in &renamed {
                let type_ = self.state.region.locals[local.0].type_;
                let Value::Local(earlier) = earlier else {
                    return Ok(false);
                };
                let earlier_type = self.state.region.locals[earlier.0].type_;
                if self.convert(type_, earlier_type)? != crate::rules::run::Conversion::Equal {
                    return Ok(false);
                }
            }
            self.same_arguments(before, node.arguments, parameters)
        })();
        self.state.region.restore(outer);
        Ok(alike?)
    }

    /// A declared former: as the block states it, or by its class.
    fn judge_declared(
        &mut self,
        judgment: Judgment,
        type_: Value<R::Unknown>,
        node: RigidNode,
        facts: &mut JudgedFacts<'_, 's, R>,
        walk: &mut Walk<R::Unknown>,
    ) -> Rule<'s, Option<Value<R::Unknown>>, R> {
        if judgment == Judgment::Depth {
            return self.reach_of_declared(node, walk);
        }
        let class = self.stated_class(node)?;
        if judgment == Judgment::Capturable && class == Some(Class::Tracked) {
            return Ok(None);
        }
        let stated = match self.known_name(node.global()) {
            Some(Known::Former {
                objective, splits, ..
            }) => match judgment {
                Judgment::Objective | Judgment::Capturable => objective,
                Judgment::Splits | Judgment::Depth => splits,
            },
            _ => Judged::ByClass,
        };
        match stated {
            Judged::Always => Ok(None),
            Judged::Never => Ok(Some(type_)),
            Judged::ByClass if judgment.of_class(class) => Ok(None),
            Judged::ByClass => Ok(Some(type_)),
            Judged::At(position) => {
                let arguments = node.arguments.unwrap_or(Arguments::NONE);
                if u32::from(position) >= arguments.count {
                    return Err(Wrong::Malformed.into());
                }
                let argument = self
                    .state
                    .region
                    .value(arguments.start + u32::from(position))
                    .ok_or(Wrong::Malformed)?;
                self.judge_part(judgment, argument, facts, walk)
            }
        }
    }

    /// What a declared former reaches: as the block states it, and
    /// otherwise what its arguments that are types reach.
    fn reach_of_declared(
        &mut self,
        node: RigidNode,
        walk: &mut Walk<R::Unknown>,
    ) -> Rule<'s, Option<Value<R::Unknown>>, R> {
        let reach = match self.known_name(node.global()) {
            Some(Known::Former { depth, .. }) => depth,
            _ => Reach::Parameters,
        };
        let arguments = node.arguments.unwrap_or(Arguments::NONE);
        let argument = |check: &mut Self, position: u32| {
            if position >= arguments.count {
                return Err(Wrong::Malformed);
            }
            check
                .state
                .region
                .value(arguments.start + position)
                .ok_or(Wrong::Malformed)
        };
        match reach {
            Reach::Nothing => return Ok(None),
            Reach::Mask(position) => {
                let bound = argument(self, u32::from(position))?;
                let bound = self.weak_head(bound)?;
                match self.state.taken(&self.run, bound)? {
                    Some((0, _)) => walk.bounds.push(Bound::Top),
                    Some((_, fields)) if fields.count == 1 => {
                        let at = self
                            .state
                            .region
                            .value(fields.start)
                            .ok_or(Wrong::Malformed)?;
                        walk.bounds.push(Bound::Number(at));
                    }
                    Some(_) => return Err(Wrong::Malformed.into()),
                    None => {
                        let whole = self.state.region.rigid(node);
                        walk.bounds.push(Bound::Part(whole));
                    }
                }
                return Ok(None);
            }
            Reach::Parameters | Reach::Trade(_) => {}
        }
        // What its arguments that are types reach, in order.
        let declared = self.state.declared_type(&self.run, node.mention)?;
        if matches!(self.weak_head(declared)?, Value::FunctionType(_)) {
            let mut telescope = self.telescope(declared)?;
            for position in 0..arguments.count {
                let binder = self.parameter(&telescope)?;
                let value = argument(self, position)?;
                if matches!(self.weak_head(binder)?, Value::Sort(..)) {
                    let mut none = |_: &mut Self, _: Value<R::Unknown>| Ok(false);
                    self.judge_part(Judgment::Depth, value, &mut none, walk)?;
                }
                if reach == Reach::Trade(position as u8) {
                    walk.bounds.push(Bound::Number(value));
                }
                self.give(&mut telescope, value)?;
            }
        }
        Ok(None)
    }

    /// A `match` that waits: each branch, the same `match` met again
    /// inside one holding.
    fn judge_match(
        &mut self,
        judgment: Judgment,
        type_: Value<R::Unknown>,
        facts: &mut JudgedFacts<'_, 's, R>,
        walk: &mut Walk<R::Unknown>,
    ) -> Rule<'s, Option<Value<R::Unknown>>, R> {
        let Value::Neutral(neutral) = type_ else {
            return Err(Wrong::Malformed.into());
        };
        let node = self.state.region.neutrals[neutral.0];
        let Some(Elimination::Match(closure)) = node.elimination else {
            return Err(Wrong::Malformed.into());
        };
        let closure = self.state.region.closures[closure.0];
        if walk
            .matches
            .iter()
            .any(|met| self.state.same_term(*met, closure))
        {
            return Ok(None);
        }
        let former = match node.eliminated() {
            Some(scrutinee) => match self.type_of_waiting(scrutinee)? {
                Some(scrutinee_type) => match self.weak_head(scrutinee_type)? {
                    Value::Rigid(former) => Some(self.state.region.rigids[former.0]),
                    _ => None,
                },
                None => None,
            },
            None => None,
        };
        // A `match` whose scrutinee's type is no `type` is read by what
        // only a fact says, as a variable is.
        let Some(former) = former else {
            return Ok(Some(type_));
        };
        walk.matches.push(closure);
        let constructors = self.state.constructor_mentions(&self.run, former.mention);
        let (written, default) = self.state.match_branches(&self.run, closure)?;
        let mut arms: Vec<(Arm, Vec<Value<R::Unknown>>)> = Vec::new();
        for (number, _) in written {
            let constructor = *constructors.get(number as usize).ok_or(Wrong::Malformed)?;
            let constructed = self.constructed(former, constructor, closure.environment)?;
            let bound: Vec<Value<R::Unknown>> = constructed
                .fields
                .into_iter()
                .map(|field| field.0)
                .collect();
            walk.inside
                .extend(bound.iter().map(|&variable| (variable, None)));
            arms.push((Arm::Constructor(number), bound));
        }
        if default {
            arms.push((Arm::Default, Vec::new()));
        }
        for (arm, bound) in arms {
            let branch = self.state.enter_branch(&self.run, closure, arm, &bound)?;
            if let Some(part) = self.judge_part(judgment, branch, facts, walk)? {
                return Ok(Some(part));
            }
        }
        Ok(None)
    }

    /// A fact of function type at values for its binders: the instance a
    /// search found for a part, whose type is the fact's result there.
    ///
    /// # Errors
    ///
    /// What applying the fact refuses.
    pub fn instance(
        &mut self,
        fact: Value<R::Unknown>,
        values: &[Value<R::Unknown>],
    ) -> Result<Value<R::Unknown>, Wrong> {
        let arguments = self.values(values);
        self.state.applied(&self.run, fact, arguments)
    }
}
