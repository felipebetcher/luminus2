//! A judgment read off a type (`language/proofs.md`, `Splits`,
//! `Objective`, No size, `Valid`, Depth; `language/concurrency.md`,
//! Masks): whether every part of a type has a property, `Objective`,
//! `Splits`, `Capturable`, `NoSize`, `Plain`, `NoMask` or `OneValue`, and
//! the bounds
//! of a mask it
//! reaches, which `depth` is the largest of (`reach`). One text, which a
//! checker runs to search and the rules run to check a decided hole
//! (`decided.rs`, `depth.rs`).
//!
//! The reach reads the same parts: a proposition, a sort and a function
//! type that runs reach nothing; an erased or tracked function type what
//! its binders and its result reach; a declared former the level of the
//! binder its declaration names (`#[depth(binder)]`, a `Mask` its bound,
//! a `Trade` its number), and what its arguments the walk enters reach,
//! but one of class `ghost`, whose values are facts and hold no token (an
//! `Invariant` reaches nothing); a part nothing computes `depth` of
//! itself, bounded by the first fact over parameters given whose result
//! is an order `depth(X) <= e` or `depth(X) < e` at an `X` matched with
//! the part (`Bound::Bounded`), which the reading of numbers states. A
//! fact decides no part of a reach: it bounds one from above, and says
//! nothing of how deep it is. A `type` met again at the same parameters
//! adds nothing, and at other parameters is read again, within
//! `Limits::unfoldings`: a reach is made of the bounds it read, so a
//! reading at new variables (`walk.rs`) would name them by those.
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
//!   `free Type` or `ghost Type`, or a token `r.f(...)` whose instance of
//!   `Fractional` is a field of `r` where its premises hold
//!   (`Converting::fractional_at_field`), for `NoMask` one whose sort is not
//!   `tracked Type` or `Type`, and for `NoSize` one whose sort is erased.
//!
//! `OneValue` (`language/proofs.md`, `OneValue`) reads the fields of a
//! record and the result of a function type, by eta: a sort fails, a
//! `type` that is no record fails, and so does a record met again inside
//! its own fields, which has no value, the one cycle that does not hold.
//! Conversion, the cut and the mend ask it with no fact and premises that
//! fail (`Check::one_value_type`), whose answer is kept by the type: a
//! fact in scope never makes two values one. Lean decides a unit-like
//! structure by its shape (`isDefEqUnitLike`), Agda a singleton record by
//! its fields (`isSingletonRecord`), and Rocq an `Axiom` irrelevant by
//! its sort `SProp`: by structure and declaration, never a hypothesis.
//! Here a declared former states it by an instance, which may have
//! premises, as an `Objective` one does.
//!
//! `NoSize` and `Plain` read what a value holds in memory
//! (`language/compilation.md`, Layout). What is not in the program has no
//! byte, so `NoSize` holds there and `Plain` fails: a type of class
//! `ghost`, `tracked` or `proposition`, and a field held at one. A
//! function type that runs is a code address, which has a byte and is no
//! number. A `type` is read as its layout lays it out, by the one
//! decision the layout takes (`constructors.rs`, `constructors_laid`), a
//! constructor whose building waits read as one that may be built: for
//! `NoSize`, none built holds, a tag fails, and each constructor built is
//! read; for `Plain`, the one constructor laid out alone is read, or with
//! no tag the one that can be built and fits the arguments by the
//! unification of the indices (`fitting_alone`, as coverage asks it), and
//! a tag, a type with no tag at arguments no one constructor is shown to
//! fit (`language/proofs.md`, `Plain`) and none built fail, as
//! zerocopy's `FromBytes` and bytemuck's `AnyBitPattern` ask a type with
//! a value. So neither says of a shape what its layout does not. And
//! where the walk of either holds at a type whose layout is closed, the
//! rule of a decided judgment computes what its definition states,
//! `whole` or `size_of` of the layout, and refuses where it differs, a
//! fault of the rules (`definition_agrees`), O(the nodes of the layout). A declared former of class `free` or `linear` answers by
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
//! A `type` met at other parameters that are not made of those above is
//! read once at new variables in their place, where it holds at every
//! value of them (`walk.rs`, `read_at_new_variables`).
//!
//! **The facts** are data whoever runs the walk gives it, each by its
//! type, in order, and the walk calls no one. The rules' are the types of the
//! hypotheses of the decided term, or the facts in the scope a lambda
//! captures in, its locals and the fields of its records at any depth
//! (`facts_among`); a checker's are those of its scope. A fact
//! `J(X)` holds at a part that converts with `X`. A fact over
//! parameters, a function type whose result is `J(X)`, holds at a part
//! its binders can be found for: matched as a rule of computation's left
//! side is (`rules_of_computation.rs`), the binders that stand alone in `X` given
//! what stands at their place in the part, and then checked, the fact at
//! those values proving `J` of a part that converts with the part
//! (`over_answers`). Which of the two a fact is, is read off its type
//! where it is asked, by the one reader of facts (`fact_answering`),
//! wherever the fact was found: no giver marks it. So a fact over
//! parameters answers in a lambda's scope as in a checker's, as a local
//! instance of Π type does in Lean and in Rocq. The walk answers what it
//! read, in its order (`FactRead`), so whoever proposes the term writes
//! the instance of each fact used: the fact applied to the values of its
//! binders, or the fact itself where it has none.
//!
//! **A premise that is no judgment**, as `0 < size(T)`, is answered by
//! a fact that converts with it. Where none does, the walk of a finished term
//! fails there; a checker's walk takes it to hold and hands it back
//! where it read it (`Premises::Owed`), for the checker to search. A
//! walk is one conjunction and stops at its first part that fails, so a
//! premise owed fails the judgment exactly where it would have stopped
//! the walk: at the first owed that fails, in the order read, before
//! anything the walk found after it. While two answers are compared to
//! tell a `type` met again (`walk.rs`, `final_answer`), a premise makes
//! the answer not final, so the `type` is read again, in either walk.
//!
//! Time: one visit of each part, each `type` at given parameters read
//! once, each part asked of the facts by one comparison for each fact,
//! and for a fact over parameters a match of its result, as deep as the
//! part. Space: the `type`s and `match`es being read and read to their
//! end, and what was read.

use crate::rules_only::ConstructorsForRules;
use crate::rules_only::EqualityForRules;
use crate::rules_only::KindsForRules;
use crate::rules_only::KnownForRules;
use crate::rules_only::MentionsForRules;
use crate::rules_only::QuestionsForRules;
use crate::rules_only::TelescopeForRules;
use crate::rules_only::WalkForRules;
use luminus_terms::{AtDeclared, Class, Declaration, Kind, Known, Member, Polarity, Target};
use luminus_values::value::ValueForm;

use crate::enumerations::{Bool, BoundForm};
use crate::types::class::Answer;

use crate::layer::Converting;
use crate::types::constructors::{ConstructorsLaid, Waiting};
use crate::types::goals::GoalHead;
use crate::types::known::Premise;
use crate::types::walk::{Kept, Part, Property, Shape};
use crate::value::{Arguments, Elimination, Environment, Global, Local, Neutral, RigidNode, Value};
use luminus_rules_block_in_work::run::{Refusal, Wrong};

use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::Rule;
pub use luminus_terms::Judgment;

/// A goal of a judgment: the judgment, and the type it is asked of.
type Asked = (Judgment, Value);

/// The facts a walk reads, each by its type, in their order: given, or
/// the facts in the scope of an environment (`facts_among`), found the
/// first time one is asked. Whether a fact is over parameters is read
/// off its type where it is asked (`fact_answering`), so every giver
/// gives types alone.
pub enum JudgedFacts<'f> {
    Given(&'f [Value]),
    Among(Environment, Option<Vec<Value>>),
}

/// What a premise that is no judgment and no fact answers is to a walk.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Premises {
    /// It fails: the rules', which searches nothing.
    Fail,
    /// It is taken to hold and handed back where it was read
    /// (`FactRead::Owed`): whoever proposes searches it.
    Owed,
}

/// What a walk of a judgment read, in its order.
#[derive(Clone, Debug)]
pub enum FactRead {
    /// The fact at `place` answered a part or a premise, at the values
    /// found for its binders (none for a fact over no parameter), and
    /// proves `type_` there.
    Fact {
        place: usize,
        binders: Vec<Value>,
        type_: Value,
    },
    /// A premise no fact answered, of the instance at the part `failing`,
    /// taken to hold: whoever proposes owes it.
    Owed { premise: Value, failing: Value },
}

/// What the walk asks of its facts.
#[derive(Clone, Copy, Debug)]
enum FactAsked {
    /// Whether a fact `J(X)` holds at a part: of the judgment, or one that
    /// answers for it (`Judgment::answered_by`), at a type `X` that
    /// converts with the part.
    Part(Judgment, Value),
    /// Whether a fact of a proposition holds: a premise of an instance
    /// that is no judgment, as `0 < size(T)`.
    Premise(Value),
    /// Whether a fact over parameters bounds the `depth` of a part:
    /// its result an order whose lower side is `depth(X)`, at an `X`
    /// that converts with the part.
    Depth(Value),
}

/// What a fact over parameters is asked of a part: a judgment of it,
/// or a bound of its `depth`.
#[derive(Clone, Copy, Debug)]
enum Subject {
    Judged(Judgment),
    Depth,
}

/// A bound of a mask a type reaches.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Bound {
    /// A `Natural`: the bound of a mask at `.At(b)`, or that of a
    /// `Trade`.
    Number(Value),
    /// What a part nothing computes reaches: `depth` of that part.
    Part(Value),
    /// A part nothing computes that a fact over parameters bounds:
    /// `depth` of it, of which the fact at `fact`, among those given,
    /// proves `proved`, an order whose higher side is `bound`.
    Bounded {
        part: Value,
        fact: usize,
        proved: Value,
        bound: Value,
    },
    /// A mask at `.Top`, above every level.
    Top,
}

/// What a type reaches (`Converting::reach_of`): its bounds, in the
/// order of the type, and the variables the walk made for the binders
/// inside it, which a part a fact bounds may name and its bound may not.
pub(crate) struct Reached {
    pub(crate) bounds: Vec<Bound>,
    pub(crate) inside: Vec<Local>,
}

/// The judgment of a walk, the facts it reads, what it read, and the
/// bounds the reach found, in the order of the type.
struct Judging<'a, 'f> {
    judgment: Judgment,
    facts: &'a mut JudgedFacts<'f>,
    premises: Premises,
    read: &'a mut Vec<FactRead>,
    bounds: Vec<Bound>,
    /// Whether a value that waits holds: what a type mentions, read
    /// where it is declared, its variables given at each use.
    open: bool,
    /// Whether the answer is kept by the type: the walk with no fact
    /// that conversion asks (`Check::one_value_type`).
    keeps: bool,
    /// Whether the walk compares two answers (`Property::comparing`).
    comparing: bool,
}

impl<'s> Converting<'_, 's> {
    /// The judgment of a goal: `J(X)` with `J` a known name of a
    /// judgment, and `X`. None for any other type. The goal is read a
    /// step at a time, so a call of a definition stated a judgment
    /// (`NoSize`, `Plain`) is its goal before it unfolds to what it
    /// states. O(the steps to its head).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn judgment_goal(&mut self, goal: Value) -> Result<Option<Asked>, Wrong> {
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
    pub fn judgment_at(&mut self, head: Value) -> Result<Option<Asked>, Wrong> {
        match head.as_it_stands_or_fault()? {
            ValueForm::Rigid(rigid) => {
                let node = self.machine.region()[rigid];
                match self.known_name(node.global()).and_then(Judgment::of) {
                    Some(judgment) => self.judgment_of(judgment, node.arguments()),
                    None => Ok(None),
                }
            }
            ValueForm::Neutral(neutral) => {
                let node = self.machine.region()[neutral];
                if let (Some(mention), Some(of), Some(arguments)) = (
                    node.head().definition(),
                    node.of(),
                    node.elimination().and_then(Elimination::arguments),
                ) && self.machine.region()[of].elimination().is_none()
                    && let Some(judgment) = self.known_name(mention.global()).and_then(Judgment::of)
                {
                    return self.judgment_of(judgment, Some(arguments));
                }
                Ok(None)
            }
            ValueForm::Sort(..)
            | ValueForm::Constructed(_)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => Ok(None),
        }
    }

    /// A judgment at its one argument; none at any other count.
    fn judgment_of(
        &mut self,
        judgment: Judgment,
        arguments: Option<Arguments>,
    ) -> Result<Option<Asked>, Wrong> {
        let Some(arguments) = arguments.filter(|arguments| arguments.count() == 1) else {
            return Ok(None);
        };
        let part = self
            .machine
            .region()
            .argument(arguments, 0)
            .ok_or(Wrong::malformed())?;
        Ok(Some((judgment, part)))
    }

    /// Whether `type_` has the property `judgment` under the facts:
    /// none where it does, and otherwise the first part that does not.
    /// What it read is added to `read`, in its order: where it handed a
    /// premise back (`Premises::Owed`), the judgment holds only where
    /// each owed does, and fails at the first that does not.
    ///
    /// # Errors
    ///
    /// The unknown a part waits on, `NotAType` for what is no type, and
    /// the bound of the check.
    pub fn judge_type(
        &mut self,
        judgment: Judgment,
        type_: Value,
        facts: &mut JudgedFacts<'_>,
        premises: Premises,
        read: &mut Vec<FactRead>,
    ) -> Rule<Option<Value>> {
        self.judge_premise_type(judgment, type_, facts, premises, read, false)
    }

    /// `judge_type`, for a premise of a walk that may compare two answers
    /// (`Property::comparing`): the premise's walk compares too.
    fn judge_premise_type(
        &mut self,
        judgment: Judgment,
        type_: Value,
        facts: &mut JudgedFacts<'_>,
        premises: Premises,
        read: &mut Vec<FactRead>,
        comparing: bool,
    ) -> Rule<Option<Value>> {
        let mut judging = Judging {
            judgment,
            facts,
            premises,
            read,
            bounds: Vec::new(),
            open: false,
            keeps: false,
            comparing,
        };
        self.forgetting_made(|check| check.walk(&mut judging, type_))
    }

    /// Whether every value of a type is one value (`language/theory.md`,
    /// What a type is made of): the walk of `OneValue` with no fact and
    /// premises that fail, which conversion, the cut and the mend ask.
    /// No fact in scope makes two values one: conversion that read
    /// hypotheses would be equality reflection, and under a false one two
    /// numbers would be one. A type that waits on an unknown is not known
    /// to be. The answer is kept by the type.
    ///
    /// # Errors
    ///
    /// What the walk refuses but an unknown and what is no type.
    pub fn one_value_type(&mut self, type_: Value) -> Result<bool, Wrong> {
        match self.one_value_walk(type_) {
            Ok(one) => Ok(one),
            Err(Refusal::Stuck(_) | Refusal::Wrong(Wrong::NotAType)) => Ok(false),
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
        }
    }

    /// `one_value_type`, with the unknown the walk waits on.
    ///
    /// # Errors
    ///
    /// What the walk refuses.
    // tidy(decides judgment_one_value): the one answer, with no fact, which conversion and the mend
    // ask
    pub(crate) fn one_value_walk(&mut self, type_: Value) -> Rule<bool> {
        let mut read = Vec::new();
        let mut judging = Judging {
            judgment: Judgment::OneValue,
            facts: &mut JudgedFacts::Given(&[]),
            premises: Premises::Fail,
            read: &mut read,
            bounds: Vec::new(),
            open: false,
            keeps: true,
            comparing: false,
        };
        let found = self.forgetting_made(|check| check.walk(&mut judging, type_));
        Ok(found?.is_none())
    }

    /// The bounds of a mask a type reaches, in the order of the type
    /// (`language/proofs.md`, Depth), a part nothing computes asked of
    /// `facts` first; none where one of them names a binder inside the
    /// type, so that `depth` of it is an atom. A part a fact bounds may
    /// name one: the reader reads its bound, which must name none
    /// (`Reached::inside`).
    ///
    /// # Errors
    ///
    /// The unknown a part waits on, `NotAType` for what is no type, and
    /// the bound of the check.
    pub(crate) fn reach_of(&mut self, type_: Value, facts: &[Value]) -> Rule<Option<Reached>> {
        let mut read = Vec::new();
        let mut judging = Judging {
            judgment: Judgment::Depth,
            facts: &mut JudgedFacts::Given(facts),
            premises: Premises::Fail,
            read: &mut read,
            bounds: Vec::new(),
            open: false,
            keeps: false,
            comparing: false,
        };
        let (found, inside) = self.taking_made(|check| check.walk(&mut judging, type_));
        found?;
        for bound in &judging.bounds {
            let (Bound::Number(value) | Bound::Part(value)) = *bound else {
                continue;
            };
            if self.may_name_any(value, &inside)? {
                return Ok(None);
            }
        }
        Ok(Some(Reached {
            bounds: judging.bounds,
            inside,
        }))
    }

    /// Whether a value names one of `locals`, or waits on an unknown and
    /// may. O(the locals), a walk of the value each.
    pub(crate) fn may_name_any(&mut self, value: Value, locals: &[Local]) -> Result<bool, Wrong> {
        for &local in locals {
            if self.names_local(value, local)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The first fact that answers what the walk asks: a fact `J(X)` of
    /// the judgment asked, or of one that answers for it, at a part that
    /// converts with `X`, or else, where the fact's type is a function
    /// type, a fact over parameters whose binders are found for the part
    /// (`over_answers`); a fact of a premise that is no judgment where its
    /// type converts with the premise. The one reader
    /// of the facts of a judgment, whoever gives them: the hypotheses of a
    /// decided term, the locals a lambda captures with, the scope of a
    /// checker. A fact after the first that answers is read by
    /// nothing, so a decided term that holds it is refused (`asked.rs`).
    /// O(the facts), one comparison each, and for a fact of function
    /// type the steps to its head and a match of its result.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    // tidy(decides fact_asked): the one reader of facts, of whoever gives them: the first that
    // answers
    fn fact_answering(
        &mut self,
        asked: FactAsked,
        facts: &mut JudgedFacts<'_>,
    ) -> Rule<Option<FactRead>> {
        if let JudgedFacts::Among(environment, None) = *facts {
            let found = self.facts_among(environment)?;
            *facts = JudgedFacts::Among(environment, Some(found));
        }
        let given: &[Value] = match facts {
            JudgedFacts::Given(given) => given,
            JudgedFacts::Among(_, found) => found.as_deref().unwrap_or_default(),
        };
        for (place, &fact) in given.iter().enumerate() {
            let plain = || FactRead::Fact {
                place,
                binders: Vec::new(),
                type_: fact,
            };
            let over = |(binders, type_)| FactRead::Fact {
                place,
                binders,
                type_,
            };
            let read = match asked {
                FactAsked::Part(judgment, part) => match self.judgment_goal(fact)? {
                    Some((answering, of)) => (judgment.answered_by(answering)
                        && self.converts_as_it_stands(of, part)?)
                    .then(plain),
                    None => self
                        .over_answers(Subject::Judged(judgment), fact, part)?
                        .map(over),
                },
                // A bound of no parameter bounds nothing alone: it is a
                // statement of the arithmetic over the atom of the part.
                FactAsked::Depth(part) => self.over_answers(Subject::Depth, fact, part)?.map(over),
                FactAsked::Premise(premise) => {
                    self.converts_as_it_stands(fact, premise)?.then(plain)
                }
            };
            if read.is_some() {
                return Ok(read);
            }
        }
        Ok(None)
    }

    /// The facts among the locals of an environment, the hypotheses of a
    /// hole there (`language/proofs.md`, Decided arithmetic, Hypotheses):
    /// each local whose type is a judgment or a proposition, a function
    /// type to one among them, and each field of a record in scope at any
    /// depth whose type is one, each by its type alone, read
    /// through the one reading of a record (`record`), as the checker's
    /// index of the scope reads it. A record met again on the way down is
    /// not entered again. O(the locals and the fields of their records).
    // tidy(ends): the fields of the records in scope, where a record met again on the way down is
    // not entered
    fn facts_among(&mut self, mut environment: Environment) -> Rule<Vec<Value>> {
        let mut facts = Vec::new();
        while let Some(frame) = environment.frame() {
            let node = self.machine.region()[frame];
            for position in 0..environment.visible() {
                let Some(local) = self
                    .machine
                    .region()
                    .frame_value(frame, position)
                    .map(|value| value.as_it_stands_or_fault())
                    .transpose()?
                    .and_then(|value| value.local())
                else {
                    continue;
                };
                let type_ = self.machine.region()[local].type_();
                let mut work: Vec<(Value, Value, Vec<Global>)> =
                    vec![(Value::local(local), type_, Vec::new())];
                while let Some((value, type_, mut inside)) = work.pop() {
                    if self.judgment_goal(type_)?.is_some()
                        || matches!(self.class_of(type_), Ok(class) if class.proposition)
                    {
                        facts.push(type_);
                        continue;
                    }
                    let Some(record) = self.record(type_)? else {
                        continue;
                    };
                    if let Some(constructor) = record.constructor.map(|node| node.global()) {
                        if inside
                            .iter()
                            .any(|&met| self.machine.same_global(met, constructor))
                        {
                            continue;
                        }
                        inside.push(constructor);
                    }
                    let fields = record.fields();
                    let Some(mut telescope) = record.telescope else {
                        continue;
                    };
                    for field in 0..fields {
                        let field_type = self.parameter(&telescope)?;
                        let field_value = self.machine.project(self.writer, value, field)?;
                        self.give(&mut telescope, field_value)?;
                        work.push((field_value, field_type, inside.clone()));
                    }
                }
            }
            environment = node.parent();
        }
        Ok(facts)
    }

    /// The values for the binders of a fact over parameters at which it
    /// proves `judgment` of `part`, and what it proves there: its result
    /// matched against `J(part)`, each binder given what stands at its
    /// place (`matched`), and then checked, the fact at those values
    /// proving the judgment of a part that converts with `part`. None
    /// where a binder is not found or the check fails: the binders are
    /// found by a match, and nothing is taken on it. O(the binders and
    /// the nodes of the part matched).
    fn over_answers(
        &mut self,
        subject: Subject,
        fact: Value,
        part: Value,
    ) -> Rule<Option<(Vec<Value>, Value)>> {
        if self.settled_head(fact)?.function_type().is_none() {
            return Ok(None);
        }
        let mut telescope = self.telescope(fact)?;
        let mut binders = Vec::new();
        while telescope.given() < telescope.count() {
            let type_ = self.parameter(&telescope)?;
            let local = self.machine.values().local(type_);
            self.give(&mut telescope, local)?;
            binders.push(local);
        }
        let result = self.result(&telescope)?;
        let Some(of) = self.subject_of(subject, result)? else {
            return Ok(None);
        };
        let mut found = vec![None; binders.len()];
        if !self.matched(of, part, &binders, &mut found)? {
            return Ok(None);
        }
        let Some(values) = found.into_iter().collect::<Option<Vec<Value>>>() else {
            return Ok(None);
        };
        let mut telescope = self.telescope(fact)?;
        for &value in &values {
            self.give(&mut telescope, value)?;
        }
        let proved = self.result(&telescope)?;
        let Some(of) = self.subject_of(subject, proved)? else {
            return Ok(None);
        };
        Ok(self
            .converts_as_it_stands(of, part)?
            .then_some((values, proved)))
    }

    /// Whether a fact is over parameters and its result bounds a
    /// `depth` (`depth_bound`), so that the walk of a `depth` asks it.
    /// O(the binders and the steps to the head of the result).
    ///
    /// # Errors
    ///
    /// The unknown the fact's type waits on, and the bound of the check.
    pub(crate) fn bounds_depth_over(&mut self, fact: Value) -> Rule<bool> {
        if self.settled_head(fact)?.function_type().is_none() {
            return Ok(false);
        }
        let mut telescope = self.telescope(fact)?;
        while telescope.given() < telescope.count() {
            let type_ = self.parameter(&telescope)?;
            let local = self.machine.values().local(type_);
            self.give(&mut telescope, local)?;
        }
        let result = self.result(&telescope)?;
        Ok(self.depth_bound(result)?.is_some())
    }

    /// What the result of a fact says its subject is: `X` of a judgment
    /// `J(X)` that answers for the one asked, or of an order whose lower
    /// side is `depth(X)`. None for any other result. O(the steps to
    /// their heads).
    fn subject_of(&mut self, subject: Subject, result: Value) -> Rule<Option<Value>> {
        Ok(match subject {
            Subject::Judged(judgment) => match self.judgment_goal(result)? {
                Some((answering, of)) if judgment.answered_by(answering) => Some(of),
                Some(_) | None => None,
            },
            Subject::Depth => self.depth_bound(result)?.map(|(of, _)| of),
        })
    }

    /// `X` and `e` of an order `depth(X) <= e` or `depth(X) < e`, read a
    /// step at a time to a call of `<=` of the `Natural`, as the reading
    /// of numbers reads an order, successors on the lower side taken
    /// off. None for any other proposition. O(the steps to its head and
    /// the successors).
    fn depth_bound(&mut self, order: Value) -> Result<Option<(Value, Value)>, Wrong> {
        let read =
            self.goal_head::<_, Wrong>(order, &mut |_, _| Ok(None), &mut |check, head| {
                let Some(neutral) = head.as_it_stands_or_fault()?.neutral() else {
                    return Ok(None);
                };
                let Some(call) = check.machine.computed_call(check.writer, neutral) else {
                    return Ok(None);
                };
                if !matches!(
                    call.computed(),
                    luminus_values::numbers::Computed::Operation(
                        luminus_terms::Operation::LessOrEqual { .. }
                    )
                ) {
                    return Ok(None);
                }
                Ok(Some((
                    check.machine.operand(&call, 0)?,
                    check.machine.operand(&call, 1)?,
                )))
            })?;
        let (low, high) = match read {
            GoalHead::Stopped(sides, _) => sides,
            GoalHead::Waits(_) | GoalHead::Result(_) => return Ok(None),
        };
        let low = self.weak_head(low)?;
        let layer = self.machine.layer(self.writer, low);
        let low = match layer.of() {
            Some(_) => match layer.rest() {
                Some(rest) => self.weak_head(rest)?,
                None => return Ok(None),
            },
            None => low,
        };
        let Some(node) = low
            .as_it_stands_or_fault()?
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        let (Some(Known::Depth { .. }), Some(arguments)) =
            (self.known_name(node.global()), node.arguments())
        else {
            return Ok(None);
        };
        if arguments.count() != 1 {
            return Ok(None);
        }
        let of = self
            .machine
            .region()
            .argument(arguments, 0)
            .ok_or(Wrong::malformed())?;
        Ok(Some((of, high)))
    }

    /// Whether `pattern`, a value over the variables `binders`, matches
    /// `target`: a binder is given the value at its place, or, given one
    /// already, that value converts with this one; a mention of one
    /// former, and a call of one variable or of a field of one, are
    /// matched argument by argument; anything else converts. A match only proposes, and
    /// whoever asks checks what it found. O(the nodes of the pattern), a
    /// level of the stack for each level of it.
    fn matched(
        &mut self,
        pattern: Value,
        target: Value,
        binders: &[Local],
        found: &mut [Option<Value>],
    ) -> Rule<bool> {
        self.nested(|check| {
            let pattern = check.settled_head(pattern)?;
            if let Some(local) = pattern.local()
                && let Some(at) = binders.iter().position(|&binder| binder == local)
            {
                return match found[at] {
                    None => {
                        found[at] = Some(target);
                        Ok(true)
                    }
                    Some(value) => Ok(check.converts_as_it_stands(value, target)?),
                };
            }
            let target = check.settled_head(target)?;
            let region = check.machine.region();
            if let Some(one) = pattern.application(region)
                && let Some(other) = target.application(region)
                && check.machine.same_global(one.global(), other.global())
            {
                let none = Arguments::NONE;
                let (one, other) = (
                    one.arguments().unwrap_or(none),
                    other.arguments().unwrap_or(none),
                );
                return check.arguments_matched(one, other, binders, found);
            }
            if let Some(one) = pattern.neutral()
                && let Some(other) = target.neutral()
                && let Some(answer) = check.spine_matched(one, other, binders, found)?
            {
                return Ok(answer);
            }
            Ok(check.converts_as_it_stands(pattern.value(), target.value())?)
        })
    }

    /// Two runs of arguments matched one by one (`matched`).
    fn arguments_matched(
        &mut self,
        pattern: Arguments,
        target: Arguments,
        binders: &[Local],
        found: &mut [Option<Value>],
    ) -> Rule<bool> {
        if pattern.count() != target.count() {
            return Ok(false);
        }
        for position in 0..pattern.count() {
            let (Some(one), Some(other)) = (
                self.machine.region().argument(pattern, position),
                self.machine.region().argument(target, position),
            ) else {
                return Err(Wrong::malformed().into());
            };
            if !self.matched(one, other, binders, found)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Two calls of one variable matched argument by argument, the calls
    /// they apply first first, a field read of it on the way matched by
    /// its number, as `A.Owned(instance, at, part)` of a key `A`
    /// (`matched`); none for two neutrals of another kind, which convert
    /// or not.
    fn spine_matched(
        &mut self,
        pattern: Neutral,
        target: Neutral,
        binders: &[Local],
        found: &mut [Option<Value>],
    ) -> Rule<Option<bool>> {
        let (one, other) = (
            self.machine.region()[pattern],
            self.machine.region()[target],
        );
        let (Some(head), Some(other_head)) = (one.head().local(), other.head().local()) else {
            return Ok(None);
        };
        let (elimination, other_elimination) = (one.elimination(), other.elimination());
        let arguments = match (
            elimination.and_then(Elimination::arguments),
            other_elimination.and_then(Elimination::arguments),
        ) {
            (Some(arguments), Some(other_arguments)) => Some((arguments, other_arguments)),
            (None, None) => match (
                elimination.and_then(Elimination::projection),
                other_elimination.and_then(Elimination::projection),
            ) {
                (Some(field), Some(other_field)) if field == other_field => None,
                (Some(_), Some(_)) => return Ok(Some(false)),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        if head != other_head {
            return Ok(Some(false));
        }
        match (one.of(), other.of()) {
            (None, None) => {}
            (Some(inner), Some(other_inner)) => {
                match self
                    .nested(|check| check.spine_matched(inner, other_inner, binders, found))?
                {
                    Some(true) => {}
                    Some(false) => return Ok(Some(false)),
                    None => return Ok(None),
                }
            }
            _ => return Ok(Some(false)),
        }
        Ok(Some(match arguments {
            Some((arguments, other_arguments)) => {
                self.arguments_matched(arguments, other_arguments, binders, found)?
            }
            None => true,
        }))
    }

    /// The first part of a type that mentions a former of its thread
    /// (`language/concurrency.md`, Masks): the walk of `NoMask` where a
    /// type variable holds, since what it stands for is asked where the
    /// type is used, and with no fact. None where it mentions none.
    ///
    /// # Errors
    ///
    /// The unknown a part waits on, and the bound of the check.
    fn mentions_of_its_thread(&mut self, type_: Value) -> Rule<Option<Value>> {
        let mut read = Vec::new();
        let mut judging = Judging {
            judgment: Judgment::NoMask,
            facts: &mut JudgedFacts::Given(&[]),
            premises: Premises::Fail,
            read: &mut read,
            bounds: Vec::new(),
            open: true,
            keeps: false,
            comparing: false,
        };
        self.forgetting_made(|check| check.walk(&mut judging, type_))
    }

    /// Whether a type that waits is of sort `proposition`.
    fn waiting_proposition(&mut self, type_: Value) -> Rule<bool> {
        match self.class_of(type_) {
            Ok(class) => Ok(class.proposition),
            Err(Refusal::Stuck(_)) => Ok(false),
            Err(wrong) => Err(wrong),
        }
    }

    /// A fact at the values a walk read for its binders (`FactRead`): the
    /// instance a search found for a part, whose type is the fact's
    /// result there, or the fact itself where it is over no parameter.
    ///
    /// # Errors
    ///
    /// What applying the fact refuses.
    pub fn instance(&mut self, fact: Value, values: &[Value]) -> Result<Value, Wrong> {
        if values.is_empty() {
            return Ok(fact);
        }
        let arguments = self.values(values);
        Ok(self.machine.applied(self.writer, fact, arguments)?)
    }
}

/// The answer of a judgment of a part: none where it holds, and
/// otherwise the first part that does not.
type Judged = Option<Value>;

impl<'s> Property<'s> for Judging<'_, '_> {
    type Answer = Judged;

    fn asked(&self) -> crate::types::walk::Asked {
        crate::types::walk::Asked::Judgment(self.judgment)
    }

    fn assumed(&self) -> Judged {
        None
    }

    // tidy(decides fact_asked): the walk asks a part
    // tidy(decides judgment_one_value): the walk at a sort and a function type
    fn leaf(
        &mut self,
        check: &mut Converting<'_, 's>,
        type_: Value,
        shape: Shape,
    ) -> Rule<Option<Judged>> {
        let judgment = self.judgment;
        if let Shape::Unknown(unknown) = shape {
            return Err(Refusal::Stuck(unknown));
        }
        // A fact that holds at a part decides it before the rules look.
        if judgment != Judgment::Depth
            && let Some(read) =
                check.fact_answering(FactAsked::Part(judgment, type_), self.facts)?
        {
            self.read.push(read);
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
                let node = check.machine.region()[closure];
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
            // A sort has many values; a function type has one where its
            // result has, by eta.
            Shape::Sort if judgment == Judgment::OneValue => fails,
            Shape::Function(_) if judgment == Judgment::OneValue => Ok(None),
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
            Shape::Ahead(_) => Err(Wrong::NotAType.into()),
            Shape::Unknown(_) => Err(Wrong::malformed().into()),
        }
    }

    // tidy(decides judgment_one_value): the walk enters the fields of a record and the result of a
    // function type
    fn enters(&self, part: &Part) -> bool {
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
                // The fields of a record, and the result of a function
                // type, one by eta.
                Judgment::OneValue => {
                    matches!(part.polarity, Polarity::Contained | Polarity::Positive)
                }
            }
    }

    // A field held at `ghost` or `tracked` has no byte, and so is no
    // number; one held at `ghost` holds no token, so nothing of a thread.
    // tidy(decides judgment_one_value): a match that names every judgment: each walks the type of a
    // part, but where the part is erased
    fn part(&mut self, check: &mut Converting<'_, 's>, part: &Part) -> Rule<Judged> {
        let erased = matches!(part.mark, Some(Class::Ghost | Class::Tracked));
        match self.judgment {
            Judgment::NoSize if erased => Ok(None),
            Judgment::Plain if erased => Ok(Some(part.type_)),
            Judgment::NoMask if part.mark == Some(Class::Ghost) => Ok(None),
            Judgment::Objective
            | Judgment::Splits
            | Judgment::Capturable
            | Judgment::NoSize
            | Judgment::Plain
            | Judgment::NoMask
            | Judgment::OneValue
            | Judgment::Depth => check.walk(self, part.type_),
        }
    }

    // What is in memory is what the layout lays out
    // (`Converting::constructors_laid`): `NoSize` reads each constructor
    // that can be built, `Plain` the one laid out alone, or with no tag
    // the one its arguments leave, which its `former` leaf asked for.
    // tidy(decides judgment_one_value): a match that names every judgment: which read the
    // constructors of a `type`
    fn constructors_read(
        &mut self,
        check: &mut Converting<'_, 's>,
        node: RigidNode,
    ) -> Rule<Option<Vec<bool>>> {
        match self.judgment {
            Judgment::NoSize | Judgment::Plain => {
                let count = check
                    .machine
                    .constructor_mentions(check.writer, node.mention())
                    .len();
                let read = match check.constructors_laid(node, Waiting::MayBeBuilt)? {
                    Some(ConstructorsLaid::Alone(alone)) => {
                        (0..count).map(|place| place == alone).collect()
                    }
                    Some(ConstructorsLaid::Untagged(_)) if self.judgment == Judgment::Plain => {
                        let type_ = check.machine.member_at(check.writer, node)?;
                        let alone = check.fitting_alone(node, type_)?;
                        luminus_terms::ConstructorNumber::each(count)
                            .map(|each| alone.is_some_and(|(number, _)| number == each))
                            .collect()
                    }
                    Some(ConstructorsLaid::Untagged(built)) => built,
                    Some(ConstructorsLaid::Empty | ConstructorsLaid::Tagged) | None => {
                        vec![false; count]
                    }
                };
                Ok(Some(read))
            }
            Judgment::Objective
            | Judgment::Splits
            | Judgment::Capturable
            | Judgment::NoMask
            | Judgment::OneValue
            | Judgment::Depth => Ok(None),
        }
    }

    fn join(&self, whole: Judged, part: Judged) -> Judged {
        whole.or(part)
    }

    fn settled(&self, answer: Judged) -> bool {
        answer.is_some()
    }

    // The facts differ from one walk to the next: only the walk with
    // none that conversion asks is kept, by whether it holds.
    fn kept(&self, answer: Judged) -> Option<Kept> {
        (self.keeps && !self.comparing).then_some(Kept::Holds(answer.is_none()))
    }

    fn unkept(&self, kept: Kept, type_: Value) -> Option<Judged> {
        match kept {
            Kept::Holds(holds) if self.keeps && !self.comparing => Some((!holds).then_some(type_)),
            Kept::Holds(_) | Kept::Class(_) | Kept::Built(_) => None,
        }
    }

    // A record met again inside its own fields has no value, and so not
    // one; every other judgment holds there, coinductively.
    // tidy(decides judgment_one_value): a record met again in its own fields has no value
    fn cycle(&self, check: &mut Converting<'_, 's>, node: RigidNode) -> Result<Judged, Wrong> {
        Ok((self.judgment == Judgment::OneValue)
            .then(|| check.machine.member_at(check.writer, node))
            .transpose()?)
    }

    // A reach is read again at other parameters: what it found is its
    // bounds, which its answer does not say.
    fn by_answer(&self, _: Judged) -> bool {
        self.judgment != Judgment::Depth
    }

    // A reach is made of the bounds of the masks it read, which a reading
    // at new variables names by those variables.
    fn answers_at_every_value(&self) -> bool {
        self.judgment != Judgment::Depth
    }

    fn records(&self) -> bool {
        true
    }

    fn comparing(&mut self, comparing: bool) -> bool {
        std::mem::replace(&mut self.comparing, comparing)
    }
}

impl<'s> Judging<'_, '_> {
    /// A variable, an application of one, a projection and a call that
    /// does not reduce hold only by a fact, but for `Splits` one whose
    /// sort is `free Type` or `ghost Type`, or a token whose instance of
    /// `Fractional` is a field of a key record; each reaches `depth` of
    /// itself.
    // tidy(decides type_of_waiting): the sort of a type that waits
    // tidy(decides judgment_one_value): the walk at a type that waits, by its sort
    fn waiting(&mut self, check: &mut Converting<'_, 's>, type_: Value) -> Rule<Option<Judged>> {
        if self.open {
            return Ok(Some(None));
        }
        let sort = check.type_of_waiting(type_)?;
        let class = match sort {
            Some(sort) => match check.settled_head(sort)?.sort_parts() {
                Some((class, _)) => class,
                None => return Err(Wrong::NotAType.into()),
            },
            None => {
                // A type that waits on an unknown waits on it here too.
                check.settled_head(type_)?;
                return Err(Wrong::NotAType.into());
            }
        };
        let by_sort = match self.judgment {
            Judgment::Objective | Judgment::Capturable | Judgment::OneValue => {
                class == Some(Class::Proposition)
            }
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
                    let bound = self.bound_of_part(check, type_)?;
                    self.bounds.push(bound);
                }
                true
            }
        };
        if by_sort {
            return Ok(Some(None));
        }
        // A token whose instance of `Fractional` is a field of a key record
        // splits where its premises hold, as a declared former by its
        // instance (`Converting::fractional_at_field`).
        if self.judgment == Judgment::Splits
            && let Some((crate::types::known::TokenHead::Spine(function), arguments)) =
                check.token_call(type_)?
            && let Some((_, premises)) = check.fractional_at_field(function, arguments)?
        {
            return self.premises_hold(check, premises, type_);
        }
        Ok(Some(Some(type_)))
    }

    /// What a part nothing computes reaches: `depth` of it, bounded by
    /// the first fact over parameters whose result bounds it
    /// (`fact_answering`), which the walk reads.
    // tidy(decides fact_asked): the walk of a `depth` asks a part nothing computes
    fn bound_of_part(&mut self, check: &mut Converting<'_, 's>, part: Value) -> Rule<Bound> {
        let Some(read) = check.fact_answering(FactAsked::Depth(part), self.facts)? else {
            return Ok(Bound::Part(part));
        };
        let FactRead::Fact {
            place,
            type_: proved,
            ..
        } = read
        else {
            return Err(Wrong::malformed().into());
        };
        let Some((_, bound)) = check.depth_bound(proved)? else {
            return Err(Wrong::malformed().into());
        };
        self.read.push(read);
        Ok(Bound::Bounded {
            part,
            fact: place,
            proved,
            bound,
        })
    }

    /// A declared former: as the block states it, by the arguments the
    /// walk enters where it gives data, and otherwise by its class.
    fn declared(
        &mut self,
        check: &mut Converting<'_, 's>,
        type_: Value,
        node: RigidNode,
    ) -> Rule<Option<Judged>> {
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
        self.premises_hold(check, premises, type_)
    }

    /// The premises of the instance at `type_`, each walked at its type
    /// or answered as a fact (`premise`): none where all hold, and
    /// otherwise the first part that fails.
    fn premises_hold(
        &mut self,
        check: &mut Converting<'_, 's>,
        premises: crate::types::known::Premises,
        type_: Value,
    ) -> Rule<Option<Judged>> {
        let judgment = self.judgment;
        for premise in premises {
            let failed = match premise {
                Premise::Judged(premise, part) if premise == judgment => check.walk(self, part)?,
                Premise::Judged(premise, part) => check.judge_premise_type(
                    premise,
                    part,
                    self.facts,
                    self.premises,
                    self.read,
                    self.comparing,
                )?,
                Premise::Fact(fact) => self.premise(check, fact, type_)?,
            };
            if failed.is_some() {
                return Ok(Some(failed));
            }
        }
        Ok(Some(None))
    }

    /// A premise that is no judgment, of the instance at `type_`: answered
    /// by a fact, or else failing, or taken to hold and owed
    /// (`Premises`). Where this walk compares two answers it makes the
    /// answer not final (`Property::comparing`), whatever the facts, so
    /// both walks read the `type` again. None where it holds or is owed, and otherwise
    /// the part that fails.
    // tidy(decides fact_asked): the walk asks a premise of an instance
    fn premise(
        &mut self,
        check: &mut Converting<'_, 's>,
        premise: Value,
        type_: Value,
    ) -> Rule<Judged> {
        if self.comparing {
            check.machine.values().assume();
            return Ok(None);
        }
        if self.premises == Premises::Owed {
            self.read.push(FactRead::Owed {
                premise,
                failing: type_,
            });
            return Ok(None);
        }
        match check.fact_answering(FactAsked::Premise(premise), self.facts)? {
            Some(read) => {
                self.read.push(read);
                Ok(None)
            }
            None => Ok(Some(type_)),
        }
    }

    /// A `type` at its arguments. Of sort `proposition` as its declaration
    /// states, it holds, its class by its fields no question here, but
    /// for `Splits`. `NoSize` and `Plain` read it as its layout lays it
    /// out (`Converting::constructors_laid`, `language/compilation.md`,
    /// Layout), a constructor whose building waits read as one that may
    /// be built: for `NoSize`, one with no constructor that can be built
    /// has no byte, and a tag is one; for `Plain`, one constructor must be
    /// laid out alone, or with no tag be the one constructor that can be
    /// built and fits the arguments by the unification of the indices,
    /// with no equation left open (`fitting_alone`, as coverage asks it;
    /// `language/proofs.md`, `Plain`), so a tag fails, a type with no
    /// tag at arguments no one constructor is shown to fit fails, and so
    /// does a type of no value, which no list of numbers is.
    // tidy(decides judgment_one_value): the walk at a `type`, one value only where it is a record
    fn former(
        &mut self,
        check: &mut Converting<'_, 's>,
        type_: Value,
        node: RigidNode,
    ) -> Rule<Option<Judged>> {
        let (holds, fails) = (Ok(Some(None)), Ok(Some(Some(type_))));
        match self.judgment {
            Judgment::NoSize => match check.constructors_laid(node, Waiting::MayBeBuilt)? {
                Some(ConstructorsLaid::Empty) => holds,
                Some(ConstructorsLaid::Tagged) => fails,
                Some(ConstructorsLaid::Alone(_) | ConstructorsLaid::Untagged(_)) => Ok(None),
                None => Err(Wrong::malformed().into()),
            },
            Judgment::Plain => match check.constructors_laid(node, Waiting::MayBeBuilt)? {
                Some(ConstructorsLaid::Alone(_)) => Ok(None),
                Some(ConstructorsLaid::Untagged(_)) => match check.fitting_alone(node, type_)? {
                    Some((_, true)) => Ok(None),
                    Some((_, false)) | None => fails,
                },
                Some(ConstructorsLaid::Empty | ConstructorsLaid::Tagged) => fails,
                None => Err(Wrong::malformed().into()),
            },
            Judgment::Splits => Ok(None),
            _ if check.stated_class(node)? == Some(Class::Proposition) => holds,
            // Of one value by eta where it is a record, by its fields.
            Judgment::OneValue if check.record(type_)?.is_none() => fails,
            Judgment::Objective
            | Judgment::Capturable
            | Judgment::NoMask
            | Judgment::OneValue
            | Judgment::Depth => Ok(None),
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
        check: &mut Converting<'_, 's>,
        node: RigidNode,
    ) -> Rule<Option<Judged>> {
        let facts = matches!(
            check.stated_class(node)?,
            Some(Class::Ghost | Class::Proposition)
        );
        let enters = if facts { Some(None) } else { None };
        let Some((_, _, _, _, Some(position), _)) = check
            .machine
            .declaration(check.writer, node.global())
            .and_then(Declaration::external)
        else {
            return Ok(enters);
        };
        let arguments = node.given();
        let values: Vec<Value> = (0..arguments.count())
            .map(|position| check.machine.region().argument(arguments, position))
            .collect::<Option<_>>()
            .ok_or(Wrong::malformed())?;
        let declared = check.machine.declared_type(check.writer, node.mention())?;
        let bound = *values
            .get(usize::from(position))
            .ok_or(Wrong::malformed())?;
        match check.depth_binder(declared, &values, position)? {
            DepthBinder::Natural => self.bounds.push(Bound::Number(bound)),
            DepthBinder::Bound => {
                let bound = check.weak_head(bound)?;
                let taken = check.machine.taken(check.writer, bound)?;
                match taken.map(|(number, fields)| (BoundForm::of_number(number), fields)) {
                    Some((Some(BoundForm::Top), _)) => self.bounds.push(Bound::Top),
                    Some((Some(BoundForm::At), fields)) if fields.count() == 1 => {
                        let at = check
                            .machine
                            .region()
                            .argument(fields, 0)
                            .ok_or(Wrong::malformed())?;
                        self.bounds.push(Bound::Number(at));
                    }
                    Some(_) => return Err(Wrong::malformed().into()),
                    None => {
                        let whole = check.machine.member_at(check.writer, node)?;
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

impl<'s> Converting<'_, 's> {
    /// What the binder at `position` of a former of type `declared` is
    /// of, given the arguments before it, or variables where there are
    /// none (admission). O(the binders before it).
    ///
    /// # Errors
    ///
    /// `Malformed` where it is of neither, and the bound of the check.
    pub fn depth_binder(
        &mut self,
        declared: Value,
        arguments: &[Value],
        position: u8,
    ) -> Rule<DepthBinder> {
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
            return Err(Wrong::malformed().into());
        }
        Ok(DepthBinder::Bound)
    }
}

impl<'s> Converting<'_, 's> {
    /// That what the definition of a judgment of memory computes at a type
    /// agrees with its walk, where the walk holds: `Plain(T)` gives a
    /// `Valid` at `T`, which holds `whole(layout(T)) == .Yes`, and
    /// `NoSize(T)` says `size_of(layout(T)) == 0`. The rules trust the walk
    /// to prove the definition (`luminus_rules`, `known.rs`), so a walk
    /// that holds where the definition computes otherwise would prove
    /// `Empty`: it is a fault of the rules, refused where the walk would be
    /// trusted. Where the layout or the computation stops at a variable,
    /// or the run plays no `layout`, `whole` or `size_of`, nothing is
    /// asked, since this only refuses. O(the nodes of the layout), a step
    /// each.
    ///
    /// # Errors
    ///
    /// `JudgedAgainstDefinition`, and the bound of the check.
    // tidy(decides judgment_one_value): a match that names every judgment: only `Plain` and
    // `NoSize` stand for a definition the rules compute
    pub fn definition_agrees(&mut self, judgment: Judgment, type_: Value) -> Result<(), Wrong> {
        let stating = match judgment {
            Judgment::Plain => luminus_terms::Stating::Whole,
            Judgment::NoSize => luminus_terms::Stating::SizeOf,
            Judgment::Objective
            | Judgment::Splits
            | Judgment::Capturable
            | Judgment::NoMask
            | Judgment::OneValue
            | Judgment::Depth => return Ok(()),
        };
        let Some(layout) = self.layout_member()? else {
            return Ok(());
        };
        let Some((_, reader)) = self.stated_mention(stating, None)? else {
            return Ok(());
        };
        let layout = self.machine.member_at(self.writer, layout)?;
        let arguments = self.machine.run_of(&[type_]);
        let laid = self.machine.applied(self.writer, layout, arguments)?;
        let arguments = self.machine.run_of(&[laid]);
        let computed = self.machine.applied(self.writer, reader, arguments)?;
        let computed = self.weak_head(computed)?;
        let agrees = match judgment {
            Judgment::Plain => self
                .machine
                .constructor_of(self.writer, computed)?
                .is_none_or(|node| node.number() == Bool::Yes.number()),
            Judgment::NoSize => self
                .closed_natural(computed)?
                .is_none_or(|words| words.iter().all(|&word| word == 0)),
            Judgment::Objective
            | Judgment::Splits
            | Judgment::Capturable
            | Judgment::NoMask
            | Judgment::OneValue
            | Judgment::Depth => true,
        };
        match agrees {
            true => Ok(()),
            false => Err(Wrong::JudgedAgainstDefinition),
        }
    }
}

/// What of `judgment.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait JudgmentForRules<'s> {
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
    fn stored_of_its_thread(&mut self, formers: &[Member]) -> Rule<Option<(Member, u32)>>;
}

impl<'s> JudgmentForRules<'s> for Converting<'_, 's> {
    fn stored_of_its_thread(&mut self, formers: &[Member]) -> Rule<Option<(Member, u32)>> {
        let root = self.machine.root();
        for &former in formers {
            let mention = self
                .machine
                .mention_of(self.writer, root, Target::Own(former), None)?;
            let (node, parameters) = self.at_variables(mention)?;
            for of in self.machine.constructor_mentions(self.writer, mention) {
                let (Some(mut telescope), _) = self.fields_of(node, of)? else {
                    continue;
                };
                let mut field = parameters.len() as u32;
                while telescope.given() < telescope.count() {
                    let mark = self.next_binder(&telescope)?.mark;
                    let type_ = self.parameter(&telescope)?;
                    if mark != Some(Class::Ghost) && self.mentions_of_its_thread(type_)?.is_some() {
                        return Ok(Some((of.global().member(), field)));
                    }
                    self.bind(&mut telescope)?;
                    field += 1;
                }
            }
        }
        Ok(None)
    }
}
