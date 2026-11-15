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
//! former the level of the binder its declaration names
//! (`#[depth(binder)]`, a `Mask` its bound, a `Trade` its number), and
//! what its arguments the walk enters reach, but one of class `ghost`,
//! whose values are facts and hold no token (an `Invariant` reaches
//! nothing); a part nothing computes `depth` of itself. A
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
//! - a declared former of class `free` or `linear` gives data: it holds
//!   as the arguments the walk enters do. One of class `proposition`
//!   holds. One of class `ghost` or `tracked` holds where the table holds
//!   an instance of the judgment at the former (`Judgment::of_declared`
//!   says which, and where the class answers alone: a `ghost` one splits,
//!   a `tracked` one is capturable), and its premises hold: the instance's
//!   type gives the binders of the former in order, then each premise a
//!   judgment at a type (`Known::Instance`), so it is applied to the
//!   arguments as they stand, with no search, and each premise is walked
//!   at its type (`Check::instance_premises`). The block states it read
//!   the instance (`Stating::Instance`); none stated, the former has none
//!   and the part fails. So an instance replaces the reading by the
//!   arguments, as an explicit impl replaces the structural rule of an
//!   auto trait in Rust, and as an `Objective` instance of Iris is per
//!   primitive, with its premises as class arguments;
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

use luminus_terms::{Class, Declaration, Kind, Known, Polarity};

use crate::rules::check::Check;
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::value::{Arguments, RigidNode, Value};
use crate::rules::walk::{Kept, Part, Property, Shape};

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

pub use luminus_terms::Judgment;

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

/// The judgment of a walk, the facts it reads, and the bounds the reach
/// found, in the order of the type.
struct Judging<'a, 'f, 's, R: Run<'s>> {
    judgment: Judgment,
    facts: &'a mut JudgedFacts<'f, 's, R>,
    bounds: Vec<Bound<R::Unknown>>,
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
        let mut judging = Judging {
            judgment,
            facts,
            bounds: Vec::new(),
        };
        let made = self.walking.made.len();
        let found = self.walk(&mut judging, type_);
        self.walking.made.truncate(made);
        found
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
        let mut none = |_: &mut Self, _: Value<R::Unknown>| Ok(false);
        let mut judging = Judging {
            judgment: Judgment::Depth,
            facts: &mut none,
            bounds: Vec::new(),
        };
        let made = self.walking.made.len();
        let found = self.walk(&mut judging, type_);
        let inside = self.walking.made.split_off(made);
        found?;
        for bound in &judging.bounds {
            let (Bound::Number(value) | Bound::Part(value)) = bound else {
                continue;
            };
            for &(inside, _) in &inside {
                if let Value::Local(local) = inside
                    && self.names_local(*value, local)?
                {
                    return Ok(None);
                }
            }
        }
        Ok(Some(judging.bounds))
    }

    /// Whether a type that waits is of sort `proposition`.
    fn waiting_proposition(&mut self, type_: Value<R::Unknown>) -> Rule<'s, bool, R> {
        match self.class_of(type_) {
            Ok(class) => Ok(class.proposition),
            Err(Refusal::Stuck(_)) => Ok(false),
            Err(wrong) => Err(wrong),
        }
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

/// The answer of a judgment of a part: none where it holds, and
/// otherwise the first part that does not.
type Judged<U> = Option<Value<U>>;

impl<'s, R: Run<'s>> Property<'s, R> for Judging<'_, '_, 's, R> {
    type Answer = Judged<R::Unknown>;

    fn asked(&self) -> crate::rules::walk::Asked {
        crate::rules::walk::Asked::Judgment(self.judgment)
    }

    fn assumed(&self) -> Judged<R::Unknown> {
        None
    }

    fn leaf(
        &mut self,
        check: &mut Check<'s, R>,
        type_: Value<R::Unknown>,
        shape: Shape<R::Unknown>,
    ) -> Rule<'s, Option<Judged<R::Unknown>>, R> {
        let judgment = self.judgment;
        if let Shape::Unknown(unknown) = shape {
            return Err(Refusal::Stuck(unknown));
        }
        // A fact that holds at a part decides it before the rules look.
        if judgment != Judgment::Depth && (self.facts)(check, type_)? {
            return Ok(Some(None));
        }
        let holds = Ok(Some(None));
        match shape {
            // A function type that runs holds no token; an erased or a
            // tracked one reaches what its binders and its result reach.
            Shape::Function(closure) if judgment == Judgment::Depth => {
                let node = check.state.region.closures[closure.0];
                if check.kind_read(node)? == Kind::Runs {
                    holds
                } else {
                    Ok(None)
                }
            }
            Shape::Sort | Shape::Function(_) | Shape::Row => holds,
            Shape::Tuple(_) => Ok(None),
            // Of sort `proposition` as its declaration states: its class
            // by its fields is no question here.
            Shape::Former(node) => {
                if judgment != Judgment::Splits
                    && check.stated_class(node)? == Some(Class::Proposition)
                {
                    holds
                } else {
                    Ok(None)
                }
            }
            Shape::Declared(node, _) => self.declared(check, type_, node),
            Shape::Branches(_) => {
                if judgment != Judgment::Splits && check.waiting_proposition(type_)? {
                    holds
                } else {
                    Ok(None)
                }
            }
            Shape::Waiting => self.waiting(check, type_),
            Shape::Ahead(_) => Err(check.refuse(type_, Wrong::NotAType)),
            Shape::Unknown(_) => Err(Wrong::Malformed.into()),
        }
    }

    fn enters(&self, part: &Part<R::Unknown>) -> bool {
        part.of_a_sort
            && match self.judgment {
                // The reach of an argument of a declared former, and of a
                // binder and the result of an erased function type, but
                // none of an argument no value holds.
                Judgment::Depth => part.polarity != Polarity::Unused,
                Judgment::Objective | Judgment::Splits | Judgment::Capturable => {
                    part.polarity == Polarity::Contained
                }
            }
    }

    fn join(&self, whole: Judged<R::Unknown>, part: Judged<R::Unknown>) -> Judged<R::Unknown> {
        whole.or(part)
    }

    fn settled(&self, answer: Judged<R::Unknown>) -> bool {
        answer.is_some()
    }

    // The facts differ from one walk to the next.
    fn kept(&self, _: Judged<R::Unknown>) -> Option<Kept> {
        None
    }

    fn unkept(&self, _: Kept) -> Option<Judged<R::Unknown>> {
        None
    }

    // A reach is read again at other parameters: what it found is its
    // bounds, which its answer does not say.
    fn by_answer(&self, _: Judged<R::Unknown>) -> bool {
        self.judgment != Judgment::Depth
    }

    fn records(&self) -> bool {
        true
    }
}

impl<'s, R: Run<'s>> Judging<'_, '_, 's, R> {
    /// A variable, an application of one, a projection and a call that
    /// does not reduce hold only by a fact, but for `Splits` one whose
    /// sort is `free Type` or `ghost Type`; each reaches `depth` of
    /// itself.
    fn waiting(
        &mut self,
        check: &mut Check<'s, R>,
        type_: Value<R::Unknown>,
    ) -> Rule<'s, Option<Judged<R::Unknown>>, R> {
        let sort = check.type_of_waiting(type_)?;
        let class = match sort {
            Some(sort) => match check.weak_head(sort)? {
                Value::Sort(class, _) => class,
                other => return Err(check.refuse(other, Wrong::NotAType)),
            },
            None => return Err(check.refuse(type_, Wrong::NotAType)),
        };
        let by_sort = match self.judgment {
            Judgment::Objective | Judgment::Capturable => class == Some(Class::Proposition),
            Judgment::Splits => {
                matches!(class, Some(Class::Free | Class::Ghost | Class::Proposition))
            }
            Judgment::Depth => {
                if class != Some(Class::Proposition) {
                    self.bounds.push(Bound::Part(type_));
                }
                true
            }
        };
        Ok(Some(if by_sort { None } else { Some(type_) }))
    }

    /// A declared former: as the block states it, by the arguments the
    /// walk enters where it gives data, and otherwise by its class.
    fn declared(
        &mut self,
        check: &mut Check<'s, R>,
        type_: Value<R::Unknown>,
        node: RigidNode,
    ) -> Rule<'s, Option<Judged<R::Unknown>>, R> {
        let judgment = self.judgment;
        if judgment == Judgment::Depth {
            return self.reach_of_declared(check, node);
        }
        let class = check.stated_class(node)?;
        // A former of class `free` or `linear` gives data, which holds no
        // token and no fact of a thread: it holds as the arguments the
        // walk enters do (`language/theory.md`, What a type is made of).
        if matches!(class, Some(Class::Free | Class::Linear)) {
            return Ok(None);
        }
        let Some(asked) = judgment.of_declared(class) else {
            return Ok(Some(None));
        };
        let Some(premises) = check.instance_premises(asked, node)? else {
            return Ok(Some(Some(type_)));
        };
        for (premise, part) in premises {
            let failed = if premise == judgment {
                check.walk(self, part)?
            } else {
                check.judge_type(premise, part, self.facts)?
            };
            if failed.is_some() {
                return Ok(Some(failed));
            }
        }
        Ok(Some(None))
    }

    /// What a declared former reaches: the level of the binder its
    /// declaration names (`#[depth(binder)]`), a `Natural` or the bound of
    /// a mask, `.Top` above every level and `.At(b)` at `b`, a bound that
    /// does not reduce to one of them reaching `depth` of the former's
    /// type; and what the arguments the walk enters reach, but of a
    /// former of class `ghost` or `proposition`, whose values are facts
    /// and hold no token, so no mask: an `Invariant` reaches nothing.
    fn reach_of_declared(
        &mut self,
        check: &mut Check<'s, R>,
        node: RigidNode,
    ) -> Rule<'s, Option<Judged<R::Unknown>>, R> {
        let facts = matches!(
            check.stated_class(node)?,
            Some(Class::Ghost | Class::Proposition)
        );
        let enters = if facts { Some(None) } else { None };
        let Some(Declaration::External {
            depth: Some(position),
            ..
        }) = check
            .state
            .declaration(&check.run, node.global(), crate::rules::run::Part::Type)
        else {
            return Ok(enters);
        };
        let arguments = node.arguments.unwrap_or(Arguments::NONE);
        let values: Vec<Value<R::Unknown>> = (0..arguments.count)
            .map(|position| check.state.region.value(arguments.start + position))
            .collect::<Option<_>>()
            .ok_or(Wrong::Malformed)?;
        let declared = check.state.declared_type(&check.run, node.mention)?;
        let bound = *values.get(usize::from(position)).ok_or(Wrong::Malformed)?;
        match check.depth_binder(declared, &values, position)? {
            DepthBinder::Natural => self.bounds.push(Bound::Number(bound)),
            DepthBinder::Bound => {
                let bound = check.weak_head(bound)?;
                match check.state.taken(&check.run, bound)? {
                    Some((0, _)) => self.bounds.push(Bound::Top),
                    Some((_, fields)) if fields.count == 1 => {
                        let at = check
                            .state
                            .region
                            .value(fields.start)
                            .ok_or(Wrong::Malformed)?;
                        self.bounds.push(Bound::Number(at));
                    }
                    Some(_) => return Err(Wrong::Malformed.into()),
                    None => {
                        let whole = check.state.region.rigid(node);
                        self.bounds.push(Bound::Part(whole));
                    }
                }
            }
        }
        Ok(enters)
    }
}

/// What the binder of the depth of a declared former is of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DepthBinder {
    /// The `Natural`: its value is the level.
    Natural,
    /// The bound of a mask: a `type` of no binder and two constructors,
    /// the first of no field, above every level, and the second of one
    /// `Natural`, the level.
    Bound,
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// What the binder at `position` of a former of type `declared` is
    /// of, given the arguments before it, or variables where there are
    /// none (admission). O(the binders before it).
    ///
    /// # Errors
    ///
    /// `Malformed` where it is of neither, and the bound of the check.
    pub fn depth_binder(
        &mut self,
        declared: Value<R::Unknown>,
        arguments: &[Value<R::Unknown>],
        position: u8,
    ) -> Rule<'s, DepthBinder, R> {
        let mut telescope = self.telescope(declared)?;
        for at in 0..usize::from(position) {
            match arguments.get(at) {
                Some(&value) => self.give(&mut telescope, value)?,
                None => {
                    self.bind(&mut telescope)?;
                }
            }
        }
        let binder = self.parameter(&telescope)?;
        if self.known_head(binder)? == Some(Known::Natural) {
            return Ok(DepthBinder::Natural);
        }
        if !self.is_bound(binder)? {
            return Err(Wrong::Malformed.into());
        }
        Ok(DepthBinder::Bound)
    }
}
