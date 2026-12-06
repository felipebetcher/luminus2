//! The check at the layer of conversion: the layer of work beneath, and
//! what conversion, the walk of a type and the facts about levels keep:
//! their answers beside the region, what the comparisons in work stand
//! inside of, what the walks are reading, the rules of computation in
//! force and the facts about levels kept.
//!
//! A checkpoint marks the region here, since the answers that follow it
//! are this layer's (`Follows`), and takes back what was kept since.
//!
//! Time: a mark costs the depth of the comparisons and of the walks in
//! work; a rollback what was kept since. Space: the answers kept.

use luminus_levels::{Keeping, LevelsKept};
use luminus_work::for_rules::WorkForRules;

use crate::class::Answered;
use crate::convert::{Comparing, Comparisons};
use crate::memos::{ConversionMemos, ConversionMemosMark};
use crate::value::{Local, RegionMark, Value};
use crate::walk::Walking;
use luminus_values::evaluate::State;
use luminus_work::builder::Writer;
use luminus_work::layer::{Layer, Ledger, Work, WorkMark};
use luminus_work::run::Wrong;

/// The check at the layer of conversion, as the layers above hold it:
/// the layer of work beneath and what conversion keeps, side by side, so
/// that a view of conversion borrows each part on its own (`view`).
pub struct ConversionLayer<'s> {
    below: Work<'s>,
    kept: ConversionKept<'s>,
}

/// What conversion, the walk of a type and the facts about levels keep.
pub struct ConversionKept<'s> {
    /// The answers conversion and the walk keep beside the values
    /// (`memos.rs`).
    pub(crate) conversion_memos: ConversionMemos,
    /// What the comparisons in work stand inside of (`convert.rs`).
    pub(crate) comparisons: Comparisons,
    /// The reading of the turn of conversion in work, which a difference
    /// found in it rests on (`convert.rs`, `different`).
    pub(crate) comparing: Option<Comparing>,
    /// What the walks of a type are reading (`walk.rs`).
    pub(crate) walking: Walking,
    /// The facts about levels the rules ask, which a check that writes a
    /// block keeps (`Check::new`, `luminus_levels`); none for a check that
    /// asks (`Check::asking`).
    pub(crate) keeping: Option<Box<Keeping<'s>>>,
    /// How many facts about levels were refused, counted by `level.rs`
    /// alone: whoever compares marks it, and asks after whether one was
    /// refused since (`levels_refused_since`). A rollback takes back
    /// those counted since its checkpoint, as it takes back the facts
    /// (`Keeping::back`): a refusal is counted on the path that stands
    /// exactly where the fact it refused was asked on that path, so the
    /// count never says a fact taken back was refused. What it decides is
    /// which of two refusals blames a comparison apart (`Level` or a
    /// mismatch), never whether it is apart.
    pub(crate) levels_refused: u32,
}

impl ConversionKept<'_> {
    /// The site of the block in work that the last fact about levels
    /// refused names, where one was. O(1).
    pub(crate) fn level_blamed(&self) -> Option<luminus_terms::Site> {
        self.keeping.as_deref().and_then(Keeping::blamed)
    }
}

/// Conversion at work: the parts of the check it reads and writes, each
/// borrowed on its own, so that the borrow checker splits them where a
/// rule reads two at once. Made by whoever holds the parts
/// (`ConversionLayer::view`, or a view of a layer above). O(1) to make.
pub struct Converting<'c, 's> {
    pub(crate) writer: &'c mut Writer<'s>,
    pub(crate) machine: &'c mut State<'s>,
    pub(crate) ledger: &'c mut Ledger<'s>,
    pub(crate) kept: &'c mut ConversionKept<'s>,
}

/// What a checkpoint holds of the layer of conversion.
pub struct ConvertingMark<'s> {
    below: WorkMark<'s>,
    region: RegionMark,
    memos: ConversionMemosMark,
    comparisons: Comparisons,
    comparing: Option<Comparing>,
    walking: Walking,
    levels_refused: u32,
    facts: Option<luminus_levels::Mark>,
}

impl<'s> ConversionLayer<'s> {
    pub(crate) fn new(below: Work<'s>, keeping: Option<Box<Keeping<'s>>>) -> Self {
        Self {
            below,
            kept: ConversionKept {
                conversion_memos: ConversionMemos::new(),
                comparisons: Comparisons::default(),
                comparing: None,
                walking: Walking::new(),
                keeping,
                levels_refused: 0,
            },
        }
    }

    /// The view of conversion, each part lent on its own. O(1).
    #[inline]
    pub(crate) fn view(&mut self) -> Converting<'_, 's> {
        let (writer, machine, ledger) = self.below.work_parts();
        Converting {
            writer,
            machine,
            ledger,
            kept: &mut self.kept,
        }
    }

    /// The site of the block in work that the last fact about levels
    /// refused names, where one was: a read of what conversion keeps,
    /// which needs no view. O(1).
    #[must_use]
    pub fn level_blamed(&self) -> Option<luminus_terms::Site> {
        self.kept.level_blamed()
    }

    /// The answers this layer keeps, with the block in work they read
    /// beside. O(1).
    pub(crate) fn memos_and_writer(
        &mut self,
    ) -> (&mut ConversionMemos, &luminus_work::builder::Writer<'s>) {
        (&mut self.kept.conversion_memos, self.below.work())
    }
}

impl<'s> Converting<'_, 's> {
    /// The same view, borrowed again for a shorter while. O(1).
    #[inline]
    pub(crate) fn again(&mut self) -> Converting<'_, 's> {
        Converting {
            writer: &mut *self.writer,
            machine: &mut *self.machine,
            ledger: &mut *self.ledger,
            kept: &mut *self.kept,
        }
    }

    /// The value of a term of the block in work (`Work::evaluate`).
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    pub(crate) fn evaluate(
        &mut self,
        term: luminus_terms::Term,
        environment: crate::value::Environment,
    ) -> Result<Value, Wrong> {
        let root = self.machine.root();
        Ok(self
            .machine
            .evaluate(self.writer, root, term, environment)?)
    }

    /// Asks the machine of evaluation with the block in work it reads.
    /// O(1) beside what `ask` costs.
    #[inline]
    pub(crate) fn evaluating<T>(
        &mut self,
        ask: impl FnOnce(&mut State<'s>, &Writer<'s>) -> T,
    ) -> T {
        ask(self.machine, self.writer)
    }

    /// What was kept of the levels, once the walk ended; none where the
    /// check kept none.
    pub(crate) fn take_levels(&mut self) -> Option<LevelsKept> {
        Some(self.kept.keeping.take()?.end())
    }

    /// What the facts kept so far state of the levels, for members of the
    /// block in work set apart in a block of their own
    /// (`Writer::freeze_group`), read by the sites of that block
    /// (`Admissions::admit_shape`); none where the check keeps no facts.
    /// The facts stay as they are. O(the facts kept, and the ranks found).
    pub(crate) fn levels_set_apart(&mut self) -> Option<LevelsKept> {
        Some(self.kept.keeping.as_deref_mut()?.so_far())
    }

    /// Closes the sort of each `type` set apart in a block of their own,
    /// `sites` giving for each site of the block in work the site of
    /// that block: the block states what the sort is the `max` of, so
    /// from here on the facts read the sort as that `max`, and nothing
    /// the block in work asks of it makes it greater (`Keeping::close`).
    /// O(the sorts of the block in work).
    pub(crate) fn close_sorts(&mut self, sites: &[Option<luminus_terms::Site>]) {
        if let Some(keeping) = self.kept.keeping.as_deref_mut() {
            keeping.close(sites);
        }
    }

    /// The site of the block in work that the last fact about levels
    /// refused names, where one was: where a cycle of levels is said.
    #[must_use]
    pub(crate) fn level_blamed(&self) -> Option<luminus_terms::Site> {
        self.kept.level_blamed()
    }

    /// The facts kept, where the check keeps them.
    pub(crate) fn kept(&mut self) -> Option<&mut Keeping<'s>> {
        self.kept.keeping.as_deref_mut()
    }

    /// Whether the check keeps the facts about levels it is asked.
    pub(crate) fn keeps_facts(&self) -> bool {
        self.kept.keeping.is_some()
    }

    /// Puts the refinement `to` in force, ending those in force until it
    /// is found, the answers that follow the region told (`Follows`): the
    /// rules' own, where a branch ends or where kept work is taken up
    /// (`refined_as`). A driver names none, so no branch's facts hold
    /// outside it. O(the refinements ended).
    pub(crate) fn refine_to(&mut self, to: Option<crate::value::Refinement>) {
        self.machine
            .values()
            .restore(to, &mut self.kept.conversion_memos);
    }

    /// Puts in force that a local is a value, the answers that follow the
    /// region told. O(1).
    pub(crate) fn refine_local(
        &mut self,
        local: crate::value::Local,
        value: crate::value::Value,
    ) -> crate::value::Refinement {
        self.machine
            .values()
            .refine(local, value, &mut self.kept.conversion_memos)
    }

    /// Puts a rule of computation in force, the answers that follow the
    /// region told. O(1).
    pub(crate) fn put_in_force(
        &mut self,
        rule: crate::value::RuleInForce,
    ) -> crate::value::Refinement {
        self.machine
            .values()
            .put_in_force(rule, &mut self.kept.conversion_memos)
    }

    /// Whether a rule of computation is in force, read as a refinement is
    /// (`Region::rule_in_force`). O(the refinements in force).
    pub(crate) fn rule_in_force(&mut self, rule: crate::value::RuleInForce) -> bool {
        self.machine.values().rule_in_force(rule)
    }

    /// Says that the position moved, the answers that read it told.
    pub(crate) fn position_moved_here(&mut self) {
        self.machine
            .values()
            .position_moved(&mut self.kept.conversion_memos);
    }

    /// Says whether two calls of one definition that wait are compared
    /// by their arguments (`Check::at_last`), and gives what was said
    /// before. O(1).
    pub(crate) fn comparing_at_last(&mut self, at_last: bool) -> bool {
        std::mem::replace(&mut self.kept.comparisons.at_last, at_last)
    }

    /// A comparison that reads shapes and no level begins or ends: the
    /// one the driver asks again of a pair blocked under such a
    /// comparison (`Check::as_asked`). O(1).
    pub(crate) fn comparisons_levels_aside(&mut self, begins: bool) {
        match begins {
            true => self.kept.comparisons.levels_aside += 1,
            false => self.kept.comparisons.levels_aside -= 1,
        }
    }

    /// The number of the shape of a member at the values given it among
    /// the shapes conversion keeps (`memos.rs`). O(the values), each
    /// shaped once, from the shapes of its parts.
    ///
    /// # Errors
    ///
    /// `Malformed` where a run of the arguments of a value is not filled.
    pub(crate) fn call_shape_number(
        &mut self,
        mention: crate::value::Mention,
        arguments: &[Value],
    ) -> Result<u32, Wrong> {
        Ok(self.machine.call_shape_number(
            self.writer,
            &mut self.kept.conversion_memos.shapes,
            mention,
            arguments,
        )?)
    }

    /// Keeps the type found for a term in an environment, with what its
    /// reading read (`memos.rs`).
    pub(crate) fn keep_type(
        &mut self,
        key: (luminus_terms::Term, crate::value::Environment),
        type_: crate::value::Value,
        reads: Option<luminus_values::answers::Reads>,
    ) {
        self.kept.conversion_memos.types.keep(key, type_, reads);
    }
}

impl<'s> std::ops::Deref for ConversionLayer<'s> {
    type Target = Work<'s>;

    fn deref(&self) -> &Work<'s> {
        &self.below
    }
}

impl<'s> std::ops::DerefMut for ConversionLayer<'s> {
    fn deref_mut(&mut self) -> &mut Work<'s> {
        &mut self.below
    }
}

impl<'s> Layer<'s> for ConversionLayer<'s> {
    fn evaluation_machine(&mut self) -> &mut State<'s> {
        self.below.evaluation_machine()
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.below.walk_stack()
    }
}

impl<'s> Layer<'s> for Converting<'_, 's> {
    #[inline]
    fn evaluation_machine(&mut self) -> &mut State<'s> {
        self.machine
    }

    #[inline]
    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.machine.stack()
    }
}

/// The refinement in force for the extent of a walk (`luminus_structures`,
/// `setting.rs`): each says what it puts in force, and the refinement in
/// force before is put back after, which ends whatever the walk put in
/// force too (`refine_to`). O(1) to put, beside the locals defined, and
/// O(the refinements ended) to put back.
pub enum Refined<'a> {
    /// The refinement given, which something kept was made under.
    As(Option<crate::value::Refinement>),
    /// A rule of computation in force beside those in force.
    Rule(crate::value::RuleInForce),
    /// Each local defined as its value, in order.
    Defining(&'a [(Local, Value)]),
    /// Nothing: what the walk puts in force ends with it.
    ByTheWalk,
}

impl<'s, L: ConvertingLayer<'s>> luminus_structures::setting::Setting<L> for Refined<'_> {
    /// The refinement in force before.
    type Before = Option<crate::value::Refinement>;

    fn put(self, check: &mut L, _: luminus_structures::setting::Bracket) -> Self::Before {
        let mut check = check.converting();
        let before = check.machine.region().refined();
        match self {
            Self::As(to) => check.refine_to(to),
            Self::Rule(rule) => {
                check.put_in_force(rule);
            }
            Self::Defining(defined) => {
                for &(local, value) in defined {
                    check.refine_local(local, value);
                }
            }
            Self::ByTheWalk => {}
        }
        before
    }

    fn put_back(before: Self::Before, check: &mut L, _: luminus_structures::setting::Bracket) {
        check.converting().refine_to(before);
    }
}

/// A check at the layer of conversion or above.
pub trait ConvertingLayer<'s>: Layer<'s> {
    /// The view of conversion, lent from the parts beneath.
    fn converting(&mut self) -> Converting<'_, 's>;
}

impl<'s> ConvertingLayer<'s> for ConversionLayer<'s> {
    #[inline]
    fn converting(&mut self) -> Converting<'_, 's> {
        self.view()
    }
}

impl<'s> ConvertingLayer<'s> for Converting<'_, 's> {
    #[inline]
    fn converting(&mut self) -> Converting<'_, 's> {
        self.again()
    }
}

/// What any layer at or above conversion runs on it, with code of its
/// own layer: a walk whose answer says whether it is final, comparisons
/// that read no level, a question whose facts about levels are not kept,
/// what the checker computes, and code under another refinement.
pub trait Aside<'s>: ConvertingLayer<'s> {
    /// The one walk over the binders of a telescope not given yet: each
    /// is met at its type under the values given before it, and given
    /// what `at` says of it, a new variable, a value of its own, or
    /// nothing where the walk stops with an answer (`telescope.rs`).
    /// O(the binders) beside `at`.
    ///
    /// # Errors
    ///
    /// What `at` refuses, and what a binder's type refuses to evaluate.
    fn over_binders<T, E: From<Wrong>>(
        &mut self,
        telescope: &mut crate::telescope::Telescope,
        mut at: impl FnMut(&mut Self, &crate::telescope::Telescope, Value) -> Result<Gives<T>, E>,
    ) -> Result<Option<T>, E> {
        while telescope.given() < telescope.count() {
            let type_ = self.converting().parameter(telescope)?;
            let value = match at(self, telescope, type_)? {
                Gives::Variable => self.converting().machine.values().local(type_).into(),
                Gives::Value(value) => value,
                Gives::Stops(answer) => return Ok(Some(answer)),
            };
            self.converting().give(telescope, value)?;
        }
        Ok(None)
    }

    /// Gives each binder of a telescope not given yet a new variable of
    /// its type, for the result after them: each type with its
    /// variable, in order. O(the binders).
    ///
    /// # Errors
    ///
    /// What a binder's type refuses to evaluate.
    fn open_binders(
        &mut self,
        telescope: &mut crate::telescope::Telescope,
    ) -> Result<Vec<(Value, Local)>, Wrong> {
        let mut opened = Vec::new();
        self.over_binders(telescope, |check, _, type_| {
            let variable = check.converting().machine.values().local(type_);
            opened.push((type_, variable));
            Ok::<_, Wrong>(Gives::<()>::Value(variable.into()))
        })?;
        Ok(opened)
    }

    /// Runs a walk and says whether what it answers is final: not where
    /// it read a `type` of the block in work that lacks constructors.
    fn answered<T>(&mut self, walk: impl FnOnce(&mut Self) -> T) -> Answered<T> {
        let unwhole = crate::walk::Unwhole(false);
        let (value, unwhole) = luminus_structures::setting::with(self, unwhole, |check| {
            let value = walk(check);
            (value, check.converting().kept.walking.unwhole)
        });
        match unwhole {
            true => Answered::NotFinal(value),
            false => Answered::Final(value),
        }
    }

    /// Runs a comparison that reads shapes and no level.
    fn levels_aside<T>(&mut self, inside: impl FnOnce(&mut Self) -> T) -> T {
        luminus_structures::setting::with(self, crate::convert::LevelsAside, inside)
    }

    /// Runs a question whoever drives the rules asks for its answer
    /// alone: each fact about levels asked inside is answered as it can
    /// stand with those kept, and none is kept. What a block states of
    /// its levels is what the typing of its terms asks, and a question
    /// asked on the way to a term is none of it. O(the facts taken back).
    fn levels_asked<T>(&mut self, inside: impl FnOnce(&mut Self) -> T) -> T {
        let mark = self.converting().kept().map(|kept| kept.mark());
        let answer = inside(self);
        if let (Some(kept), Some(mark)) = (self.converting().kept.keeping.as_deref_mut(), mark) {
            kept.back(mark);
        }
        answer
    }

    /// Runs `run` as the checker runs what it computes, with its memory:
    /// there an allocation never fails (`equation.rs`, `allocated_call`).
    /// The rule is put in force as a refinement of the region
    /// (`RuleInForce`), so what is in force is part of every answer kept:
    /// one that read the rule lives in it, and one found before that
    /// waits is not read under it. O(1) beside `run`, and what ending the
    /// refinement forgets.
    fn in_checker<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        let rule = Refined::Rule(crate::value::RuleInForce::AllocationNeverFails);
        luminus_structures::setting::with(self, rule, run)
    }

    /// Runs `inside` under the refinement `to`, and comes back to the one
    /// in force before: the refinement something kept was made under,
    /// which the rules read off what they kept. O(the refinements between
    /// the two, both ways) beside `inside`.
    fn refined_as<T>(
        &mut self,
        to: Option<crate::value::Refinement>,
        inside: impl FnOnce(&mut Self) -> T,
    ) -> T {
        luminus_structures::setting::with(self, Refined::As(to), inside)
    }
}

/// What a walk over the binders of a telescope gives the one it meets
/// (`Aside::over_binders`).
pub enum Gives<T> {
    /// A new variable of its type.
    Variable,
    /// A value a rule found of its type.
    Value(Value),
    /// Nothing: the walk stops there with this answer.
    Stops(T),
}

impl<'s, L: ConvertingLayer<'s>> Aside<'s> for L {}

impl<'s> luminus_work::layer::CheckpointPart<'s> for ConversionLayer<'s> {
    type Mark = ConvertingMark<'s>;

    /// Marks this layer and the ones beneath. Every field is named here.
    /// O(the depth of the comparisons and walks in work).
    fn checkpoint_mark(&mut self) -> ConvertingMark<'s> {
        let below = self.below.checkpoint_mark();
        let ConversionKept {
            conversion_memos,
            comparisons,
            comparing,
            walking,
            keeping,
            levels_refused,
        } = &mut self.kept;
        ConvertingMark {
            below,
            region: self.below.state_mut().values().checkpoint(),
            memos: conversion_memos.mark(),
            comparisons: comparisons.clone(),
            comparing: *comparing,
            walking: walking.clone(),
            levels_refused: *levels_refused,
            facts: keeping.as_deref().map(Keeping::mark),
        }
    }

    /// Gives up what this layer and the ones beneath did since a mark;
    /// the facts about levels kept since stay where `keep_levels` says.
    fn checkpoint_back(&mut self, mark: ConvertingMark<'s>, keep_levels: bool) {
        let ConvertingMark {
            below,
            region,
            memos,
            comparisons,
            comparing,
            walking,
            levels_refused,
            facts,
        } = mark;
        let kept = &mut self.kept;
        self.below
            .state_mut()
            .values()
            .rollback(region, &mut kept.conversion_memos);
        kept.conversion_memos.back(memos);
        kept.comparisons = comparisons;
        kept.comparing = comparing;
        kept.walking = walking;
        kept.levels_refused = levels_refused;
        if let (Some(keeping), Some(facts), false) =
            (kept.keeping.as_deref_mut(), facts, keep_levels)
        {
            keeping.back(facts);
        }
        self.below.checkpoint_back(below, keep_levels);
    }

    /// Keeps what this layer and the ones beneath did since a mark.
    fn checkpoint_kept(&mut self, mark: ConvertingMark<'s>) {
        self.below.state_mut().values().commit(mark.region);
        self.below.checkpoint_kept(mark.below);
    }
}

impl<'s> luminus_work::layer::Ends<'s> for ConversionLayer<'s> {
    type Beneath = Work<'s>;

    /// Ends the check and gives back the layer of work.
    fn into_beneath(self) -> Work<'s> {
        self.below
    }
}
