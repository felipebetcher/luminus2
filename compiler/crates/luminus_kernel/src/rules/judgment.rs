//! A judgment read off a type (`language/proofs.md`, `Splits`,
//! `Objective`, No size, `Valid`, Depth; `language/concurrency.md`,
//! Masks): whether every part of a type has a property, `Objective`,
//! `Splits`, `Capturable`, `NoSize`, `Plain` or `NoMask`, and the bounds
//! of a mask it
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
//!   `free Type` or `ghost Type`, for `NoMask` one whose sort is not
//!   `tracked Type` or `Type`, and for `NoSize` one whose sort is erased.
//!
//! `NoSize` and `Plain` read what a value holds in memory
//! (`language/compilation.md`, Layout). What is not in the program has no
//! byte, so `NoSize` holds there and `Plain` fails: a type of class
//! `ghost`, `tracked` or `proposition`, and a field held at one. A
//! function type that runs is a code address, which has a byte and is no
//! number. A `type` is read at the constructors that can be built: for
//! `NoSize`, none holds, and two of a `type` that needs a tag fail; for
//! `Plain`, the one its indices leave (`Check::alone`), and none fails,
//! as zerocopy's `FromBytes` and bytemuck's `AnyBitPattern` ask a type
//! with a value. A declared former of class `free` or `linear` answers by
//! its instance, so one with no instance has a byte and is not plain:
//! the integer types and `Byte` are plain by theirs, a `Pointer` has
//! none. `NoMask` holds where no `tracked` former without an instance is
//! met, a part held at `ghost` holding none; the walk where a variable
//! holds is what a type mentions (`mentions_of_its_thread`).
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

use luminus_terms::{AtDeclared, Class, Declaration, Kind, Known, Member, Polarity, Target};

use crate::rules::built::Built;
use crate::rules::class::Answer;

use crate::rules::check::Check;
use crate::rules::known::Premise;
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::shape::GoalHead;
use crate::rules::value::{Arguments, Elimination, Head, RigidNode, Value};
use crate::rules::walk::{Kept, Part, Property, Shape};

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

pub use luminus_terms::Judgment;

/// A goal of a judgment: the judgment, and the type it is asked of.
pub type Asked<U> = (Judgment, Value<U>);

/// The facts of whoever runs the walk: whether one holds of a part or of
/// a premise.
pub type JudgedFacts<'f, 's, R> =
    dyn FnMut(&mut Check<'s, R>, FactAsked<<R as Run<'s>>::Unknown>) -> Rule<'s, bool, R> + 'f;

/// What the walk asks of the facts of whoever runs it.
#[derive(Clone, Copy, Debug)]
pub enum FactAsked<U> {
    /// Whether a fact `J(X)` holds at a part: of the judgment, or one that
    /// answers for it (`Judgment::answered_by`), at a type `X` that
    /// converts with the part.
    Part(Judgment, Value<U>),
    /// Whether a fact of a proposition holds: a premise of an instance
    /// that is no judgment, as `0 < size(T)`.
    Premise(Value<U>),
}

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
    /// Whether a value that waits holds: what a type mentions, read
    /// where it is declared, its variables given at each use.
    open: bool,
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The judgment of a goal: `J(X)` with `J` a known name of a
    /// judgment, and `X`. None for any other type. The goal is read a
    /// step at a time, so a call of a definition stated a judgment
    /// (`NoSize`, `Plain`) is its goal before it unfolds to what it
    /// states. O(the steps to its head).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn judgment_goal(
        &mut self,
        goal: Value<R::Unknown>,
    ) -> Result<Option<Asked<R::Unknown>>, Wrong> {
        let read = self.goal_head(goal, &mut |_, _| Ok(None), &mut |check, head| {
            check.judgment_at(head)
        })?;
        Ok(match read {
            GoalHead::Stopped(asked, _) => Some(asked),
            GoalHead::Waits(_) | GoalHead::Result(_) => None,
        })
    }

    /// The judgment a head is, at its one argument: a known former of one,
    /// or a call of a definition stated one. None for any other head. What
    /// `judgment_goal` stops at, for a reader of a goal that stops there.
    ///
    /// # Errors
    ///
    /// `Malformed` for a call of no argument.
    pub fn judgment_at(
        &mut self,
        head: Value<R::Unknown>,
    ) -> Result<Option<Asked<R::Unknown>>, Wrong> {
        match head {
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                match self.known_name(node.global()).and_then(Judgment::of) {
                    Some(judgment) => self.judgment_of(judgment, node.arguments),
                    None => Ok(None),
                }
            }
            Value::Neutral(neutral) => {
                let node = self.state.region.neutrals[neutral.0];
                if let (Head::Definition(mention), Some(of), Some(Elimination::Apply(arguments))) =
                    (node.head, node.of, node.elimination)
                    && self.state.region.neutrals[of.0].elimination.is_none()
                    && let Some(judgment) = self.known_name(mention.global()).and_then(Judgment::of)
                {
                    return self.judgment_of(judgment, Some(arguments));
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    /// A judgment at its one argument; none at any other count.
    fn judgment_of(
        &mut self,
        judgment: Judgment,
        arguments: Option<Arguments>,
    ) -> Result<Option<Asked<R::Unknown>>, Wrong> {
        let Some(arguments) = arguments.filter(|arguments| arguments.count == 1) else {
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
            open: false,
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
        let mut none = |_: &mut Self, _: FactAsked<R::Unknown>| Ok(false);
        let mut judging = Judging {
            judgment: Judgment::Depth,
            facts: &mut none,
            bounds: Vec::new(),
            open: false,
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

    /// The first fact, of the types given, that answers what the walk
    /// asks: a fact `J(X)` of the judgment asked, or of one that answers
    /// for it, at a part that converts with `X`; a fact of a premise that
    /// is no judgment where its type converts with the premise. The one
    /// reader of the facts of a judgment, whoever holds them: the
    /// hypotheses of a decided term, the locals a lambda captures with. A
    /// fact after the first that answers is read by nothing, so a decided
    /// term that holds it is refused (`asked.rs`). O(the facts), one
    /// comparison each.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(crate) fn first_answering(
        &mut self,
        asked: FactAsked<R::Unknown>,
        types: &[Value<R::Unknown>],
    ) -> Result<Option<usize>, Wrong> {
        for (place, &type_) in types.iter().enumerate() {
            let answers = match asked {
                FactAsked::Part(judgment, part) => match self.judgment_goal(type_)? {
                    Some((fact, of)) => {
                        judgment.answered_by(fact) && self.converts_as_it_stands(of, part)?
                    }
                    None => false,
                },
                FactAsked::Premise(premise) => self.converts_as_it_stands(type_, premise)?,
            };
            if answers {
                return Ok(Some(place));
            }
        }
        Ok(None)
    }

    /// The first part of a type that mentions a former of its thread
    /// (`language/concurrency.md`, Masks): the walk of `NoMask` where a
    /// type variable holds, since what it stands for is asked where the
    /// type is used, and with no fact. None where it mentions none.
    ///
    /// # Errors
    ///
    /// The unknown a part waits on, and the bound of the check.
    pub fn mentions_of_its_thread(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Rule<'s, Option<Value<R::Unknown>>, R> {
        let mut none = |_: &mut Self, _: FactAsked<R::Unknown>| Ok(false);
        let mut judging = Judging {
            judgment: Judgment::NoMask,
            facts: &mut none,
            bounds: Vec::new(),
            open: true,
        };
        let made = self.walking.made.len();
        let found = self.walk(&mut judging, type_);
        self.walking.made.truncate(made);
        found
    }

    /// The first field of a constructor of the `type`s of a block whose
    /// type mentions a former of its thread, which no field may
    /// (LUS4025): the constructor and the number of the field among its
    /// binders. A field held at `ghost` holds no token. Each field is read
    /// once, at the parameters of its `type` as variables. O(the parts of
    /// the fields).
    ///
    /// # Errors
    ///
    /// The unknown a field waits on, and the bound of the check.
    pub fn stored_of_its_thread(
        &mut self,
        formers: &[Member],
    ) -> Rule<'s, Option<(Member, u32)>, R> {
        let root = self.state.root;
        for &former in formers {
            let mention = self
                .state
                .mention_of(&self.work, root, Target::Own(former), None)?;
            let (node, parameters) = self.at_variables(mention)?;
            for of in self.state.constructor_mentions(&self.work, mention) {
                let (Some(mut telescope), _) = self.fields_of(node, of)? else {
                    continue;
                };
                let mut field = parameters.len() as u32;
                while telescope.given() < telescope.count() {
                    let mark = self.next_binder(&telescope)?.mark;
                    let type_ = self.parameter(&telescope)?;
                    if mark != Some(Class::Ghost) && self.mentions_of_its_thread(type_)?.is_some() {
                        return Ok(Some((of.global().member, field)));
                    }
                    self.bind(&mut telescope)?;
                    field += 1;
                }
            }
        }
        Ok(None)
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
        self.state.applied(&self.work, fact, arguments)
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
        if judgment != Judgment::Depth && (self.facts)(check, FactAsked::Part(judgment, type_))? {
            return Ok(Some(None));
        }
        let holds = Ok(Some(None));
        let fails = Ok(Some(Some(type_)));
        // What has no byte: `NoSize` holds there, and no byte is a value
        // of it, so `Plain` fails.
        if matches!(judgment, Judgment::NoSize | Judgment::Plain)
            && check.class_of(type_)?.in_program == Answer::No
        {
            return if judgment == Judgment::NoSize {
                holds
            } else {
                fails
            };
        }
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
            // A function value in the program is a code address, one word,
            // and so is no list of numbers; no type is either.
            Shape::Sort | Shape::Function(_) | Shape::Row
                if matches!(judgment, Judgment::NoSize | Judgment::Plain) =>
            {
                if judgment == Judgment::NoSize && !matches!(shape, Shape::Function(_)) {
                    holds
                } else {
                    fails
                }
            }
            Shape::Sort | Shape::Function(_) | Shape::Row => holds,
            Shape::Tuple(_) => Ok(None),
            Shape::Former(node) => self.former(check, type_, node),
            Shape::Declared(node, _) => self.declared(check, type_, node),
            Shape::Branches(_) => {
                if !matches!(judgment, Judgment::Splits | Judgment::Plain)
                    && check.waiting_proposition(type_)?
                {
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
                Judgment::Objective
                | Judgment::Splits
                | Judgment::Capturable
                | Judgment::NoSize
                | Judgment::Plain
                | Judgment::NoMask => part.polarity == Polarity::Contained,
            }
    }

    // A field held at `ghost` or `tracked` has no byte, and so is no
    // number; one held at `ghost` holds no token, so nothing of a thread.
    fn part(
        &mut self,
        check: &mut Check<'s, R>,
        part: &Part<R::Unknown>,
    ) -> Rule<'s, Judged<R::Unknown>, R> {
        let erased = matches!(part.mark, Some(Class::Ghost | Class::Tracked));
        match self.judgment {
            Judgment::NoSize if erased => Ok(None),
            Judgment::Plain if erased => Ok(Some(part.type_)),
            Judgment::NoMask if part.mark == Some(Class::Ghost) => Ok(None),
            _ => check.walk(self, part.type_),
        }
    }

    // What is in memory is what can be built: `NoSize` reads each
    // constructor that can be, and `Plain` the one its indices leave,
    // which its `former` leaf asked for.
    fn constructors_read(
        &mut self,
        check: &mut Check<'s, R>,
        node: RigidNode,
    ) -> Rule<'s, Option<Vec<bool>>, R> {
        match self.judgment {
            Judgment::NoSize => Ok(Some(
                check
                    .constructors_built(node)?
                    .into_iter()
                    .map(|built| built != Built::Never)
                    .collect(),
            )),
            Judgment::Plain => {
                let type_ = check.state.region.rigid(node);
                let alone = check.alone(type_)?;
                let count = check
                    .state
                    .constructor_mentions(&check.work, node.mention)
                    .len();
                Ok(Some(
                    (0..count)
                        .map(|number| alone == Some(number as u32))
                        .collect(),
                ))
            }
            _ => Ok(None),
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
        if self.open {
            return Ok(Some(None));
        }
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
            Judgment::NoSize => {
                matches!(
                    class,
                    Some(Class::Ghost | Class::Tracked | Class::Proposition)
                )
            }
            Judgment::Plain => false,
            Judgment::NoMask => matches!(
                class,
                Some(Class::Free | Class::Linear | Class::Ghost | Class::Proposition)
            ),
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
        let asked = match judgment.at_declared(class) {
            AtDeclared::Holds => return Ok(Some(None)),
            AtDeclared::Fails => return Ok(Some(Some(type_))),
            AtDeclared::Arguments => return Ok(None),
            AtDeclared::Instance(asked) => asked,
        };
        let Some(premises) = check.instance_premises(asked, node)? else {
            return Ok(Some(Some(type_)));
        };
        for premise in premises {
            let failed = match premise {
                Premise::Judged(premise, part) if premise == judgment => check.walk(self, part)?,
                Premise::Judged(premise, part) => check.judge_type(premise, part, self.facts)?,
                Premise::Fact(fact) => {
                    (!(self.facts)(check, FactAsked::Premise(fact))?).then_some(type_)
                }
            };
            if failed.is_some() {
                return Ok(Some(failed));
            }
        }
        Ok(Some(None))
    }

    /// A `type` at its arguments. Of sort `proposition` as its declaration
    /// states, it holds, its class by its fields no question here, but
    /// for `Splits`. For `NoSize`, one with no constructor that can be
    /// built has no byte, and one with two that needs a tag has one
    /// (`language/compilation.md`, Layout); for `Plain`, the indices must
    /// leave one constructor that can be built, so a tag fails, and so
    /// does a type of no value, which no list of numbers is.
    fn former(
        &mut self,
        check: &mut Check<'s, R>,
        type_: Value<R::Unknown>,
        node: RigidNode,
    ) -> Rule<'s, Option<Judged<R::Unknown>>, R> {
        let (holds, fails) = (Ok(Some(None)), Ok(Some(Some(type_))));
        match self.judgment {
            Judgment::NoSize => {
                let built = check.constructors_built(node)?;
                let can = built.iter().filter(|&&built| built != Built::Never).count();
                if can == 0 {
                    holds
                } else if can > 1 && check.needs_tag(node.global())? {
                    fails
                } else {
                    Ok(None)
                }
            }
            Judgment::Plain => {
                if check.alone(type_)?.is_none() {
                    fails
                } else {
                    Ok(None)
                }
            }
            Judgment::Splits => Ok(None),
            _ if check.stated_class(node)? == Some(Class::Proposition) => holds,
            _ => Ok(None),
        }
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
            .declaration(&check.work, node.global(), crate::rules::run::Part::Kind)
        else {
            return Ok(enters);
        };
        let arguments = node.arguments.unwrap_or(Arguments::NONE);
        let values: Vec<Value<R::Unknown>> = (0..arguments.count)
            .map(|position| check.state.region.value(arguments.start + position))
            .collect::<Option<_>>()
            .ok_or(Wrong::Malformed)?;
        let declared = check.state.declared_type(&check.work, node.mention)?;
        let bound = *values.get(usize::from(position)).ok_or(Wrong::Malformed)?;
        match check.depth_binder(declared, &values, position)? {
            DepthBinder::Natural => self.bounds.push(Bound::Number(bound)),
            DepthBinder::Bound => {
                let bound = check.weak_head(bound)?;
                match check.state.taken(&check.work, bound)? {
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
