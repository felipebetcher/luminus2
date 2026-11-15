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

use luminus_terms::{Class, Judged as JudgedBy, Kind, Known, Polarity, Reach};

use crate::rules::check::Check;
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::value::{Arguments, RigidNode, Value};
use crate::rules::walk::{Kept, Part, Property, Shape};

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
        if judgment == Judgment::Capturable && class == Some(Class::Tracked) {
            return Ok(Some(None));
        }
        let stated = match check.known_name(node.global()) {
            Some(Known::Former {
                objective, splits, ..
            }) => match judgment {
                Judgment::Objective | Judgment::Capturable => objective,
                Judgment::Splits | Judgment::Depth => splits,
            },
            _ => JudgedBy::ByClass,
        };
        match stated {
            JudgedBy::Always => Ok(Some(None)),
            JudgedBy::Never => Ok(Some(Some(type_))),
            // A former of class `free` or `linear` gives data, which
            // holds no token and no fact of a thread: it holds as the
            // arguments the walk enters do (`language/theory.md`, What a
            // type is made of).
            JudgedBy::ByClass if matches!(class, Some(Class::Free | Class::Linear)) => Ok(None),
            JudgedBy::ByClass if judgment.of_class(class) => Ok(Some(None)),
            JudgedBy::ByClass => Ok(Some(Some(type_))),
            JudgedBy::At(position) => {
                let arguments = node.arguments.unwrap_or(Arguments::NONE);
                if u32::from(position) >= arguments.count {
                    return Err(Wrong::Malformed.into());
                }
                let argument = check
                    .state
                    .region
                    .value(arguments.start + u32::from(position))
                    .ok_or(Wrong::Malformed)?;
                Ok(Some(check.walk(self, argument)?))
            }
        }
    }

    /// What a declared former reaches: as the block states it, and
    /// otherwise what the arguments the walk enters reach.
    fn reach_of_declared(
        &mut self,
        check: &mut Check<'s, R>,
        node: RigidNode,
    ) -> Rule<'s, Option<Judged<R::Unknown>>, R> {
        let reach = match check.known_name(node.global()) {
            Some(Known::Former { depth, .. }) => depth,
            _ => Reach::Parameters,
        };
        let arguments = node.arguments.unwrap_or(Arguments::NONE);
        let argument = |check: &mut Check<'s, R>, position: u32| {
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
            Reach::Nothing => Ok(Some(None)),
            Reach::Mask(position) => {
                let bound = argument(check, u32::from(position))?;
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
                Ok(Some(None))
            }
            Reach::Parameters => Ok(None),
            // What its arguments that are types reach, in order, with its
            // number in its place.
            Reach::Trade(number) => {
                let declared = check.state.declared_type(&check.run, node.mention)?;
                if matches!(check.weak_head(declared)?, Value::FunctionType(_)) {
                    let mut telescope = check.telescope(declared)?;
                    for position in 0..arguments.count {
                        let binder = check.parameter(&telescope)?;
                        let value = argument(check, position)?;
                        if matches!(check.weak_head(binder)?, Value::Sort(..)) {
                            check.walk(self, value)?;
                        }
                        if position == u32::from(number) {
                            self.bounds.push(Bound::Number(value));
                        }
                        check.give(&mut telescope, value)?;
                    }
                }
                Ok(Some(None))
            }
        }
    }
}
