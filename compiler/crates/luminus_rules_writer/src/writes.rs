//! The rules that write a term beside the node of a rule: a value written
//! back where a node states it, a hole, a part bound in front of the
//! statement in work, and a term that only checks bound with its type
//! where the rules infer (`luminus_terms`, `inferable.rs`): a solution
//! (`solution_of`) and a part (`with_its_type`).
//!
//! Time: each is O(1) beside the quote of the value it writes back; the
//! class of a term written where the rules infer is read down the results
//! of its sequences, O(their statements), and one that only checks is
//! bound at the cost of its type written back.

use luminus_rules_block_in_work::entries::Leaned;
use luminus_rules_block_in_work::layer::HoldsWork;
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_conversion::rules_only::UndecidedForRules;
use luminus_rules_typing::layer::HoldsTyping;
use luminus_rules_typing::reads::TypingReads;
use luminus_rules_typing::rules_only::CheckedEntriesForRules;
use luminus_rules_typing::rules_only::DecidedForRules;
use luminus_rules_typing::rules_only::GivenForRules;
use luminus_rules_typing::rules_only::HoldsForRules;
use luminus_rules_typing::rules_only::LayerReadsForRules;
use luminus_rules_typing::rules_only::OpenEntriesForRules;
use luminus_rules_typing::rules_only::ReadsBack;
use luminus_rules_typing::rules_only::ScopeForRules;
use luminus_rules_typing::rules_only::SequenceForRules;
use luminus_rules_typing::rules_only::TypedForRules;
use luminus_rules_typing::rules_only::TypedPartsForRules;
use luminus_rules_typing::rules_only::TypesForRules;
use luminus_rules_typing::rules_only::WritesForRules;
use luminus_rules_use_count::layer::HoldsCounting;
use luminus_rules_use_count::rules_only::EntriesForRules;
use luminus_rules_use_count::rules_only::LogForRules;
use luminus_rules_use_count::rules_only::LogReadsForRules;
use luminus_rules_use_count::rules_only::{BeganForRules, WalkGaveForRules};

use luminus_terms::{Bound, Inferable, Read as _, Term, Unknown};

use crate::layer::Writing;
use crate::value::{Environment, Local, Value};
use luminus_rules_block_in_work::entries::Verdict;
use luminus_rules_block_in_work::run::{Given, Refusal, Wrong};
use luminus_rules_conversion::undecided::Conversion;
use luminus_rules_typing::entries::ReadAs;
use luminus_rules_typing::entries::Showing;
use luminus_rules_typing::in_attempt::InAttempt;
use luminus_rules_typing::kernel::scope::Sequence;
use luminus_rules_typing::layer::commit_if_ok;
use luminus_rules_typing::quote::{
    ClosedBinder, Escape, LiftedProofs, Renaming, Target, quote, quote_closed, quote_entered,
    quote_over_locals, quote_renamed, quote_within,
};
use luminus_rules_typing::termination::bodies::AwaitedSignature;
use luminus_rules_typing::typed::{Expected, Typed};
use luminus_rules_typing::waiting::Fitted;

/// A binder of the goal of a decided term. The function type is erased,
/// and nothing in it counts what it closes over: each binder is held
/// `ghost`, so a token in scope is no value used once it takes
/// (`language/theory.md`, Where marks are written).
fn ghost_binder(type_: Term) -> luminus_terms::Binder {
    luminus_terms::Binder {
        type_,
        name: None,
        mark: Some(luminus_terms::Class::Ghost),
        constant: false,
        default: luminus_terms::Default::Written,
    }
}

/// The goal of a decided term as it is written: the locals named by
/// their binders, the binders so far, what the term is applied to for
/// each binder before the hypotheses, and the calls lifted.
struct Closing {
    naming: Vec<(Local, luminus_terms::BinderLevel)>,
    binders: Vec<(luminus_terms::Variable, luminus_terms::Binder)>,
    applied: Vec<Applied>,
    lifted: LiftedProofs,
}

/// What a decided term is applied to for a binder before its hypotheses:
/// a local it is closed over, or a call judged at the site.
#[derive(Clone, Copy, Debug)]
enum Applied {
    Local(Local),
    Call(Value),
}

impl Applied {
    /// The value the term is applied to.
    fn value(self) -> Value {
        match self {
            Applied::Local(local) => Value::local(local),
            Applied::Call(call) => call,
        }
    }
}

/// The goal of a decided term, written and typed as the rule types it
/// (`Check::closed_goal`), and what the term is applied to for each
/// binder before its hypotheses: a local, or a call judged at the site.
/// Only `closed_goal` makes one, so a decided hole is written with a goal
/// the rules typed.
#[derive(Clone, Debug)]
pub struct ClosedGoal {
    goal: Value,
    applied: Vec<Applied>,
}

impl ClosedGoal {
    /// The goal, a closed function type.
    pub fn goal(&self) -> Value {
        self.goal
    }

    /// What the term is applied to for each binder before its hypotheses.
    pub fn applied(&self) -> impl Iterator<Item = Value> + '_ {
        self.applied.iter().map(|applied| applied.value())
    }

    /// How many binders come before the hypotheses: what the term is
    /// applied to before them.
    ///
    /// # Errors
    ///
    /// `Malformed` past the number of binders a term holds.
    pub fn locals(&self) -> Result<u32, Wrong> {
        u32::try_from(self.applied.len()).map_err(|_| Wrong::malformed())
    }
}

impl<'s> Writing<'_, 's> {
    /// The rule of a solution: an unknown is the value a comparison found
    /// it equals, written in the unknown's scope, through `renaming`
    /// where the unknown is read in another environment than its own.
    /// A term that only checks is written as the name of a sequence that
    /// binds it with the type of the unknown (`solution_of`). What
    /// writing did on the way is given up where the value cannot be
    /// written, and the answer then says why. Conversion is untyped, so
    /// nothing shows that the value has the type of the unknown: the
    /// term is checked against it (`Check::give_checked`), and where that
    /// check waits on another unknown nothing is given and the answer
    /// says what it waits on.
    ///
    /// # Errors
    ///
    /// What writing the value back refuses.
    pub fn solve_to(
        &mut self,
        unknown: Unknown,
        value: Value,
        renaming: Option<Renaming>,
    ) -> Result<Result<(), Escape>, Wrong> {
        self.solve_written(unknown, |check| match renaming {
            Some(renaming) => quote_renamed(&mut check.typing(), value, unknown, renaming),
            None => quote(&mut check.typing(), value, Target::ScopeOf(unknown)),
        })
    }

    /// The rule of a solution of an unknown applied to distinct variables
    /// out of its scope: it is the function of them whose body is the
    /// value the comparison found (`quote_over_spine`), at its type, a
    /// function type of as many binders.
    ///
    /// # Errors
    ///
    /// What writing the value back refuses.
    pub fn solve_to_spine(
        &mut self,
        unknown: Unknown,
        type_: Value,
        spine: &[crate::value::Local],
        value: Value,
        restricts: luminus_rules_typing::quote::Restricts,
    ) -> Result<Result<(), Escape>, Wrong> {
        self.solve_written(unknown, |check| {
            luminus_rules_typing::quote::quote_over_spine(
                &mut check.typing(),
                value,
                unknown,
                type_,
                spine,
                restricts,
            )
        })
    }

    /// Solves an unknown to the term `write` writes in its scope, what
    /// writing did given up where it cannot be written, or where the
    /// check of the term against the unknown's type waits: the entry is
    /// then given nothing, and the answer says what the check waits on.
    fn solve_written(
        &mut self,
        unknown: Unknown,
        write: impl FnOnce(&mut Self) -> Result<Term, Escape>,
    ) -> Result<Result<(), Escape>, Wrong> {
        let given = commit_if_ok(self, |writing| {
            let mentions = writing.typing.own_written();
            write(writing).and_then(|term| writing.give_written(unknown, term, mentions))
        });
        match given {
            Ok(()) => Ok(Ok(())),
            Err(Escape::Wrong(wrong)) => Err(wrong),
            Err(escape) => Ok(Err(escape)),
        }
    }

    /// Gives an unknown a term written back in its scope: bound with the
    /// unknown's type where the driver of a finished term only checks it, what it
    /// mentions of the block in work logged, and given through the check
    /// of its type (`Check::give_checked`). `mentions` is how many
    /// mentions of the block in work quote had written before it. A term
    /// of another type is `Escape::OtherType`, which whoever offered it
    /// weighs: a pair of unification at two types solves nothing, and a
    /// value a stage proposes at another type is a fault.
    fn give_written(&mut self, unknown: Unknown, term: Term, mentions: u64) -> Result<(), Escape> {
        let type_ = self.entries.type_of(unknown).ok_or(Wrong::malformed())?;
        let term = self.solution_of(unknown, term, type_)?;
        // No rule walked the solution where the unknown stands: what it
        // mentions of the block in work is logged as the driver of a finished term
        // logs it there.
        if self.typing.own_written() != mentions {
            let home = self.entry_environment(unknown).ok_or(Wrong::malformed())?;
            self.typing().written_read(term.term(), home)?;
        }
        match self.typing().give_checked(unknown, term) {
            Ok(()) => Ok(()),
            Err(Refusal::Wrong(Wrong::Given(Given::Type))) => Err(Escape::OtherType),
            Err(refusal) => Err(refusal.into()),
        }
    }

    /// The goal of a decided term (`language/proofs.md`, The `decided`
    /// term), written and typed as the rule types it (`decided_goal`): the
    /// function type of a binder for each local it reads, each of its
    /// type over those before it, then a binder for each hypothesis at the
    /// type the reading read it at, to what it proves,
    /// `function (l: L, .., h: H, ..) -> G`. A local with a value is no
    /// binder: it is written where it is mentioned as its value under its
    /// type (`quote_closed`), so the goal mentions nothing of the scope.
    /// A call in what the goal writes that is judged where its locals
    /// stand, as `held_bounded(at)` in the proof the value of an operator
    /// holds, is a binder of its own among those of the locals, before the
    /// first whose type writes it, of the type of the call, and the term
    /// is applied to the call there (`LiftedProofs`): the goal reads each
    /// local as at its site (`language/memory.md`, Arrays: "a local of a
    /// hole, as it was at the site"), and the call is judged at the site,
    /// where the term is applied, as where it was made.
    ///
    /// The checker writes the goal before it searches it, and searches
    /// what the rule reads of it (`Typing::decided_reading`); the hole is
    /// then written with this goal (`closed_decided`), so the certificate
    /// is found for the problem the rule checks it against, by
    /// construction. What writing did is kept with the goal, and given up
    /// where it escapes or the rules refuse it. O(the locals and the
    /// terms written), and a type written again for each time it meets
    /// calls with no binder yet; the hypotheses and the goal are written
    /// twice, once to meet what they lift before the first hypothesis.
    ///
    /// # Errors
    ///
    /// What the rules refuse of the goal written: a fault of whoever
    /// proposed it.
    pub fn closed_goal(
        &mut self,
        goal: Value,
        types: &[Value],
        locals: &[Local],
    ) -> Result<Result<ClosedGoal, Escape>, Refusal> {
        let closed = commit_if_ok(self, |writing| {
            let (term, applied) = writing
                .closed_goal_term(goal, types, locals)
                .map_err(Unwritten::Escape)?;
            let goal = writing
                .typing()
                .decided_goal(term)
                .map_err(Unwritten::Refused)?;
            Ok(ClosedGoal { goal, applied })
        });
        Unwritten::answer(closed)
    }

    /// The term of a closed goal (`closed_goal`), and what it is applied
    /// to for each binder before the hypotheses.
    fn closed_goal_term(
        &mut self,
        goal: Value,
        types: &[Value],
        locals: &[Local],
    ) -> Result<(Term, Vec<Applied>), Escape> {
        let mut closing = Closing {
            naming: Vec::with_capacity(locals.len()),
            binders: Vec::with_capacity(locals.len() + types.len()),
            applied: Vec::with_capacity(locals.len()),
            lifted: LiftedProofs::default(),
        };
        for local in locals {
            let type_ = self.machine.region()[*local].type_();
            let type_ = self.closed_lifting(type_, &mut closing)?;
            let at = self.writer.builder.bind();
            closing.binders.push((at, ghost_binder(type_)));
            closing.applied.push(Applied::Local(*local));
            closing.naming.push((*local, at.level()));
        }
        // The hypotheses and the goal stand after every binder of a local
        // and of a call: what they lift is bound before the first of them.
        for &value in types.iter().chain(std::iter::once(&goal)) {
            self.closed_lifting(value, &mut closing)?;
        }
        for type_ in types {
            let type_ = self.closed_written(*type_, &mut closing)?;
            let at = self.writer.builder.bind();
            closing.binders.push((at, ghost_binder(type_)));
        }
        let proved = self.closed_written(goal, &mut closing)?;
        let builder = &mut self.writer.builder;
        let closed = builder.function_type(luminus_terms::Kind::Erased, &closing.binders, proved);
        Ok((closed.term(), closing.applied))
    }

    /// The decided term of a closed goal, written where the builder stands
    /// in the scope of the unknown under the binders of `outer`, applied
    /// to what it reads: `decided(function (l: L, .., h: H, ..) -> G)(l,
    /// .., h, ..)`. The goal is closed, so it is written as it is; the
    /// locals, the calls and the hypotheses the term is applied to are
    /// written at the site, a local of a branch of a proof by cases as
    /// the binder `outer` gives it. A local the term is applied to whose
    /// value is an unknown not solved yet is a name reserved in front of
    /// a statement still walked, as the one that binds this very hole:
    /// the term would be read through itself (`Escape::Occurs`). O(the
    /// goal and the terms written).
    // tidy(decides builder_decided): the hole the checker read in the block in work
    pub(crate) fn closed_decided(
        &mut self,
        unknown: Unknown,
        decided: &crate::proof::DecidedPart,
        outer: &[(crate::value::Local, luminus_terms::BinderLevel)],
    ) -> Result<Term, Escape> {
        let crate::proof::DecidedPart {
            goal: ClosedGoal { goal, applied },
            hypotheses,
            certificate,
        } = decided;
        for applied in applied {
            if let Applied::Local(local) = *applied
                && let Some(value) = self.converting().local_value(local)
            {
                let value = self.machine.force(self.writer, value)?;
                if self.machine.flexible(value).is_some() {
                    return Err(Escape::Occurs);
                }
            }
        }
        let mut lifted = LiftedProofs::default();
        let goal = quote_closed(&mut self.typing(), *goal, &[], &mut lifted)?;
        if !lifted.take_met().is_empty() {
            return Err(Wrong::malformed().into());
        }
        let count = u32::try_from(applied.len()).map_err(|_| Escape::Wrong(Wrong::malformed()))?;
        let callee = self.writer.builder.decided(goal, count, certificate);
        let mut arguments = Vec::with_capacity(applied.len() + hypotheses.len());
        for value in applied
            .iter()
            .map(|applied| applied.value())
            .chain(hypotheses.iter().copied())
        {
            arguments.push(quote_within(&mut self.typing(), value, unknown, outer)?);
        }
        Ok(self.writer.builder.application(callee, &arguments).term())
    }

    /// A value written closed over the binders so far, each call it meets
    /// with no binder yet given one first, before the value is written
    /// again (`LiftedProofs`). O(the value, once for each time it meets
    /// such calls, and the types of the calls).
    fn closed_lifting(&mut self, value: Value, closing: &mut Closing) -> Result<Term, Escape> {
        loop {
            let term = quote_closed(
                &mut self.typing(),
                value,
                &closing.naming,
                &mut closing.lifted,
            )?;
            let met = closing.lifted.take_met();
            if met.is_empty() {
                return Ok(term);
            }
            for (number, call) in met {
                if closing.lifted.is_bound(number) {
                    continue;
                }
                let type_ = self
                    .typing()
                    .type_of_value(call)?
                    .ok_or(Wrong::malformed())?;
                // The type of a call may hold calls of its own, each a
                // binder before it: a level of the stack for each.
                let type_ = self.nested(|check| check.closed_lifting(type_, closing))?;
                let at = self.writer.builder.bind();
                closing.binders.push((at, ghost_binder(type_)));
                closing.applied.push(Applied::Call(call));
                closing.lifted.bind(number, at.level());
            }
        }
    }

    /// A value written closed over the binders so far, where every call
    /// it lifts has its binder: a hypothesis or the goal, whose calls were
    /// bound before the first hypothesis.
    fn closed_written(&mut self, value: Value, closing: &mut Closing) -> Result<Term, Escape> {
        let term = quote_closed(
            &mut self.typing(),
            value,
            &closing.naming,
            &mut closing.lifted,
        )?;
        if closing.lifted.take_met().is_empty() {
            Ok(term)
        } else {
            Err(Wrong::malformed().into())
        }
    }

    /// A term written in the scope of an unknown, to solve it, of type
    /// `type_` there, as a term that infers: an unknown stands wherever a
    /// term does, where the rules infer too (`luminus_terms`,
    /// `inferable.rs`). One that only checks is the name of a sequence
    /// that binds it with that type, written in the unknown's scope
    /// (`TermBuilder::bound_with_type`). O(the type) for a term that only
    /// checks, and the results of its sequences otherwise.
    ///
    /// # Errors
    ///
    /// What writing the type in the unknown's scope refuses: the term
    /// then solves nothing.
    // tidy(decides bound_with_type): a solution that only checks, at the type of its unknown
    // tidy(decides inferable): the solution of an unknown, bound with the type of the unknown where
    // it only checks
    pub(crate) fn solution_of(
        &mut self,
        unknown: Unknown,
        term: Term,
        type_: Value,
    ) -> Result<Inferable, Escape> {
        let term = match self.writer.inferable(term) {
            Ok(term) => return Ok(term),
            Err(term) => term,
        };
        let type_term = commit_if_ok(self, |writing| {
            quote(&mut writing.typing(), type_, Target::ScopeOf(unknown))
        })?;
        let builder = &mut self.writer.builder;
        let detached = builder.detach(builder.unknown_depth(unknown));
        let bound = builder.bound_with_type(term, type_term);
        builder.attach(detached);
        Ok(bound)
    }
}

impl<'s> Writing<'_, 's> {
    /// The value of an unknown made in the scope now, read here: what a
    /// comparison that would solve it compares. O(1).
    ///
    /// # Errors
    ///
    /// None yet: reading an unknown refuses nothing.
    pub fn unknown_read_here(&mut self, unknown: Unknown) -> Result<Value, Wrong> {
        let term = self.writer.builder.unknown_mention(unknown);
        let environment = self.writer.environment_now();
        self.working().evaluate(term.term(), environment)
    }

    /// The rule of the unknown that stands for a part whose walk waits
    /// on another: a hole where a type is asked, whose term holds what
    /// the part will hold once a walk taken up later gives it
    /// (`fill_unknown`), as the part would where it is taken
    /// (`holds.rs`, `Pending`). O(1).
    ///
    /// # Errors
    ///
    /// None yet: making an unknown refuses nothing.
    pub fn walk_waits(&mut self, expected: Expected) -> Result<(Unknown, Typed), Refusal> {
        let (unknown, typed) = self.typing().hole(expected)?;
        self.typing.walk_waits_for(unknown);
        Ok((unknown, typed.standing_for_walk(unknown)))
    }

    /// A new unknown of a value that is a type, in the scope where the
    /// writer stands: a hole the checker fills itself. The value is asked
    /// to be a type (`as_type`), so a goal no rule typed is no hole.
    /// O(reading its type).
    ///
    /// # Errors
    ///
    /// `NotAType` where the value is no type.
    pub fn hole_of(&mut self, type_: Value) -> Result<(Unknown, Typed), Refusal> {
        let expected = self.typing().as_type(type_)?;
        self.typing().hole(expected)
    }

    /// Fills an unknown that stood for a part whose walk waited: the
    /// part, walked in the unknown's scope, is its solution, and shows
    /// its type where it was walked at the unknown's. Where it was walked
    /// at another, the answer is the fit of the part's type to the
    /// unknown's, as the rule of a part found where a type is asked
    /// compares them (`checked`), with the comparison it left blocked
    /// beside it (`Fitted`), which whoever filled it goes on from. The
    /// value is given at once, so that comparison is owed at once
    /// (`owed.rs`): the block stands only once conversion finds it equal.
    /// O(1) beside the fit and the type written.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the part was not written in the unknown's scope,
    /// or under its refinement, where the refinement in force is not the
    /// unknown's, or where the part holds events of a walk apart not
    /// placed; `Given` where
    /// the unknown is no open entry or has a value; and what the fit
    /// refuses.
    pub fn fill_unknown(
        &mut self,
        unknown: Unknown,
        mut part: Typed,
    ) -> Result<Fitted<()>, Refusal> {
        if part.depth() != self.writer.builder.unknown_depth(unknown) {
            return Err(Wrong::Misplaced.into());
        }
        // The part was walked in the unknown's scope, under its
        // refinement or one around it, and is fitted under that
        // refinement alone (`Check::in_scope_of`): what a branch entered
        // since learned shows nothing of the unknown.
        self.work.alive(part.attempt())?;
        let refined = self.entries.refinement(unknown).flatten();
        if self.entry_environment(unknown) != Some(part.environment())
            || self.converting().refinement() != refined
            || !self.machine.region().encloses(part.refined(), refined)
        {
            return Err(Wrong::Misplaced.into());
        }
        // The walk that gives it placed its events where it stood
        // (`Check::taken_up`): none are left to stand here.
        if part.carries_events() {
            return Err(Wrong::Misplaced.into());
        }
        let type_ = self.converting().entry_type(unknown).ok_or(Wrong::Given(
            luminus_rules_block_in_work::run::Given::NotOpen,
        ))?;
        // As the rule of a part found where a type is asked compares
        // (`checked`): a type belongs to a marked sort by its class.
        let waiting = if part.type_() == type_ {
            Vec::new()
        } else {
            match self
                .typing()
                .has_type_or_waits(part.type_(), type_, |check| {
                    check.value(&part).map_err(Refusal::from)
                })? {
                luminus_rules_typing::waiting::Compared::Holds => Vec::new(),
                luminus_rules_typing::waiting::Compared::Waits(blocked, comparison) => {
                    vec![(blocked, comparison)]
                }
            }
        };
        let fitted = Fitted::owed_now(&mut self.typing(), (), waiting);
        // A term that only checks is bound with the unknown's type, which
        // the part fits.
        let term = self
            .solution_of(unknown, part.term(), type_)
            .map_err(Refusal::from)?;
        self.working()
            .fill_entry(unknown, term, Showing::of_type(type_))?;
        // What the part holds is taken where the unknown was.
        let holding = part.holding_taken();
        self.typing().pending_given(unknown, holding)?;
        Ok(fitted)
    }

    /// Gives up the part a walk taken up gave for an unknown that a
    /// comparison solved while the walk waited, its value compared with
    /// the solution: what the part holds is taken where the unknown was,
    /// as `fill_unknown` takes it, and the answer is the comparison of the
    /// part's value with the solution, the two to be one, owed at once
    /// where conversion leaves it blocked (`Fitted::owed_now`). O(the
    /// holdings of the unknown taken, and the comparison).
    ///
    /// # Errors
    ///
    /// `Misplaced` where the unknown has no solution, or where the part
    /// was not walked in its scope, or made in an attempt given up; and
    /// `Mismatch` where the value and the solution are apart.
    pub fn given_for_solved(
        &mut self,
        unknown: Unknown,
        mut part: Typed,
    ) -> Result<Fitted<()>, Refusal> {
        self.work.alive(part.attempt())?;
        let solution = luminus_terms::Read::solution(&*self.writer, unknown);
        let environment = self.entry_environment(unknown);
        let (Some(solution), Some(environment)) = (solution, environment) else {
            return Err(Wrong::Misplaced.into());
        };
        if environment != part.environment() {
            return Err(Wrong::Misplaced.into());
        }
        let found = self.typing().value(&part)?;
        let holding = part.holding_taken();
        self.typing().pending_given(unknown, holding)?;
        self.typing().given_up(part);
        let expected = self.working().evaluate(solution, environment)?;
        let levels = self.conversion.levels_mark();
        let comparison = self.converting().comparison_to_be_one(found, expected);
        let waiting = match self.converting().conversion(found, expected)? {
            Conversion::Blocked(blocked) => vec![(blocked, comparison)],
            answer @ (Conversion::Equal | Conversion::Apart(_)) => {
                let refused = self.conversion.levels_refused_since(levels);
                self.converting()
                    .fitted_after(comparison, answer, refused)?;
                Vec::new()
            }
        };
        Ok(Fitted::owed_now(&mut self.typing(), (), waiting))
    }

    /// A value that is a type, written back and typed by the rules over
    /// the term written, where nothing is counted: what a node needs
    /// where a value is all a driver has, as the type of a binder a
    /// result names by its parameter. The
    /// term is the value written, by quote; its type is what the rules
    /// find of that term, so no type is told. O(the term written).
    ///
    /// # Errors
    ///
    /// What writing the value back refuses, and what the rules refuse of
    /// the term written.
    pub fn written_typed(&mut self, value: Value) -> Result<Typed, Refusal> {
        self.written_typed_naming(value, &[])
    }

    /// A value written back as an operand of the binder that takes it, of
    /// type `expected` where it is known: the term written by quote, typed by the
    /// rules where the part stands, so what it uses is counted at that
    /// binder, as a walk of the finished term counts it. A term
    /// the driver of a finished term only checks, a function or a tuple, is checked
    /// against `expected`, as it stands in the finished term; any other is
    /// inferred, and the rule that takes it compares the type. A part
    /// walked apart (`Check::part_apart`) holds the events.
    /// O(the term written).
    ///
    /// # Errors
    ///
    /// What writing the value back refuses, and what the rules refuse of
    /// the term written.
    pub fn written_operand(
        &mut self,
        value: Value,
        expected: Option<Value>,
    ) -> Result<Typed, Refusal> {
        let term = self.typing().stated_value(value, Value::sort(None), &[])?;
        let environment = self.writer.environment_now();
        let typed = self.typing().operand_read(term, environment, expected)?;
        self.typing().stands_inside(&typed);
        Ok(typed)
    }

    /// A type written back as `written_typed` does, read as the declared
    /// type of the member in work: where it is a function type, its
    /// binders are the parameters the calls in it are read against
    /// (`bodies.rs`, `AwaitedSignature`).
    ///
    /// # Errors
    ///
    /// As `written_typed`.
    pub fn written_signature(
        &mut self,
        value: Value,
        signature: AwaitedSignature,
    ) -> Result<Typed, Refusal> {
        let term = self.typing().stated_value(value, Value::sort(None), &[])?;
        self.written_read_back(term, ReadAs::Signature(signature))
    }

    /// Reads a type written back where the writer stands: the values were
    /// made by rules that compared their parts, so what stays blocked is
    /// handed back (`Check::read_at`).
    fn written_read_back(&mut self, term: Term, read: ReadAs) -> Result<Typed, Refusal> {
        let environment = self.writer.environment_now();
        self.typing().read_at(term, environment, read, true)
    }

    /// A type written back as `written_typed` does, where each local of
    /// `naming` is written as the binder at the level beside it: a
    /// binder opened since that stands for the local.
    ///
    /// # Errors
    ///
    /// What writing the type back refuses.
    pub fn written_typed_naming(
        &mut self,
        value: Value,
        naming: &[(crate::value::Local, luminus_terms::BinderLevel)],
    ) -> Result<Typed, Refusal> {
        let term = self
            .typing()
            .stated_value(value, Value::sort(None), naming)?;
        self.written_read_back(term, ReadAs::Inferred)
    }

    /// A value written back as `written_typed_naming` writes a type, of
    /// type `expected`, read as an operand is (`ReadAs::Operand`): a
    /// function or a tuple, whose type the rules do not find, is checked
    /// against `expected`. O(the term written).
    ///
    /// # Errors
    ///
    /// What writing the value back refuses.
    pub fn written_naming_of_type(
        &mut self,
        value: Value,
        naming: &[(crate::value::Local, luminus_terms::BinderLevel)],
        expected: Value,
    ) -> Result<Typed, Refusal> {
        let term = self
            .typing()
            .stated_value(value, Value::sort(None), naming)?;
        self.written_read_back(term, ReadAs::Operand(expected))
    }

    /// A function type written back with a binder before its own for each
    /// local of `closed`, each local written as its binder, and typed by
    /// the rules over the term written, as `written_typed` is: the type of
    /// a function read where it is written, as the declared type of a
    /// member of its own over the locals it closes over
    /// (`quote_over_locals`), read as the declared type of that member in
    /// work, which `signature` awaits. O(the term written).
    ///
    /// # Errors
    ///
    /// `Stuck` where the type holds an unknown not solved, `Malformed`
    /// where it mentions a local out of the scope that is not among
    /// `closed`, and what the rules refuse of the term written.
    pub fn written_over_locals(
        &mut self,
        type_: Value,
        closed: &[ClosedBinder],
        signature: AwaitedSignature,
    ) -> Result<Typed, Refusal> {
        let term = quote_over_locals(&mut self.typing(), type_, closed).map_err(Refusal::from)?;
        self.written_read_back(term, ReadAs::Signature(signature))
    }

    /// A function type written back with a binder of no name after its
    /// first for each type of `entered`, and typed by the rules over the
    /// term written, as `written_typed` is: the type of `main` a
    /// statement declares, with the binders its body is entered under
    /// (`quote_entered`). O(the term written).
    ///
    /// # Errors
    ///
    /// `Stuck` where the type holds an unknown not solved, and what the
    /// rules refuse of the term written.
    pub fn written_entered(&mut self, type_: Value, entered: &[Value]) -> Result<Typed, Refusal> {
        let term = quote_entered(&mut self.typing(), type_, entered).map_err(Refusal::from)?;
        self.written_read_back(term, ReadAs::Inferred)
    }

    /// The rule of a part given where the rules infer, as the function of
    /// a call, the value a field is read of or a statement opens or takes
    /// apart, or the scrutinee of a `match` (`luminus_terms`,
    /// `inferable.rs`): the part as it is where its term infers, and
    /// otherwise the sequence that binds it with its type and gives its
    /// name (`with_its_type_bound`). `began` is where its walk began. A
    /// part walked apart stays apart: the sequence stands where a rule
    /// takes it, as the part would have. O(the statements of the
    /// sequences down its results), and the type written back where it is
    /// bound.
    ///
    /// # Errors
    ///
    /// What binding it refuses.
    pub fn with_its_type(
        &mut self,
        part: Typed,
        began: luminus_rules_use_count::log::Began,
    ) -> Result<Typed<Inferable>, Refusal> {
        let part = match self.typing().inferred(part) {
            Ok(inferred) => {
                self.counting().began_unused(began)?;
                return Ok(inferred);
            }
            Err(part) => part,
        };
        match part.standing_anywhere() {
            Ok(walked) => {
                luminus_rules_typing::layer::Typing::part_apart(self, move |check: &mut Self| {
                    check.with_its_type_bound(walked, began)
                })
            }
            Err(part) => self.with_its_type_bound(part, began),
        }
    }

    /// A part that only checks, given where the rules infer: the sequence
    /// that binds it with its type and gives its name, `{ x: T = part; x
    /// }`, which the one writer of it writes where the writer stands
    /// (`TermBuilder::bound_with_type`), typed by the rules of a sequence
    /// over that term: the part bound in front of the name, from where
    /// its walk `began` (`bind_in_front`), and the name. The answer is the
    /// name's part, whose type the rules find. O(the type written back).
    // tidy(decides bound_with_type): a part that only checks where the rules infer, typed by the
    // rules of a sequence over the term written
    fn with_its_type_bound(
        &mut self,
        part: Typed,
        began: luminus_rules_use_count::log::Began,
    ) -> Result<Typed<Inferable>, Refusal> {
        let stated = self
            .typing()
            .stated_value(part.type_(), Value::sort(None), &[])?;
        let value = self.typing().here(&part);
        let term = self.writer.builder.bound_with_type(value, stated);
        let environment = self.writer.environment_now();
        let node = luminus_rules_block_in_work::builder::Fresh::read(term.term(), environment);
        let mut sequence = self.typing().sequence(node, None, 1);
        let binding = self.bind_in_front(&mut sequence, (part, began), None, false)?;
        let local = binding;
        let Some((_, result)) = self.writer.form(term.term()).sequence() else {
            return Err(Wrong::malformed().into());
        };
        let inside = sequence.open(self.work)?.inside();
        let name = luminus_rules_block_in_work::builder::Fresh::read(result, inside);
        let name = self.typing().variable(name, local)?;
        let typed = match self.typing().sequence_ends(node, sequence, name)? {
            luminus_rules_typing::waiting::Next::Step(typed) => typed,
            // No type is expected of the sequence, so its result is
            // compared with none.
            luminus_rules_typing::waiting::Next::Waits(_) => return Err(Wrong::malformed().into()),
        };
        self.typing()
            .inferred(typed)
            .map_err(|_| Wrong::malformed().into())
    }

    /// The rule of a part bound in front of the statement in work: a
    /// statement of the sequence that binds a name, unnamed in the
    /// source, to the part, of the type the rule found for it, which the
    /// statement states. The answer is the binding; the name's binder is
    /// open in the writer, and the scope stands inside it, where the
    /// sequence is written; where the rules read one written already, the
    /// name's statement is read in it (`with_its_type_bound`). A `constant`
    /// is a part the checker computed (`Check::computed`). `began` is
    /// where the walk of the part began: the name is closed where what
    /// was walked since is, as the rules read the statement, and what was
    /// typed since is what the name binds: a call that is no term makes
    /// it a new value, one that leans on a member not decided yet makes it
    /// lean so, and from here on neither is counted unbound but in what
    /// the sequence holds. The answer is the binding.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Malformed` where the sequence has no name left, and
    /// what writing the type back refuses.
    pub fn bind_in_front(
        &mut self,
        sequence: &mut InAttempt<Sequence>,
        (mut part, began): (Typed, luminus_rules_use_count::log::Began),
        name: Option<&str>,
        constant: bool,
    ) -> Result<Local, Refusal> {
        self.counting().began_taken(&began)?;
        let mark = began.raised();
        let verdict = self.count.verdict_since(mark);
        let members = self.count.undecided_since(mark).to_vec();
        let members = &members[..];
        // The name stands where the part did, once, in its statement:
        // what the part holds, whole, is the name's.
        let holding = part.holding_taken();
        self.typing().take(&part)?;
        let type_ = part.type_();
        let writes = sequence.open(self.work)?.writes();
        let stated = match writes {
            true => Some(self.typing().stated_value(type_, Value::sort(None), &[])?),
            false => None,
        };
        let value = self.typing().value(&part)?;
        self.typing().room(sequence, 1);
        let sequence = sequence.open(self.work)?;
        let binding = self.typing().name_value(
            sequence.names_mut(),
            (None, constant, began.entry()),
            type_,
            value,
            verdict,
            members,
        )?;
        self.typing().local_holds(binding, holding);
        if let Some(stated) = stated {
            let at = sequence.next_at();
            let stated = self
                .typing()
                .statement_written(at, stated, Value::sort(None))?;
            let value = self.typing().statement_part(at, 0, &part)?;
            let name = name.map(|name| self.writer.builder.name(name));
            let name = self.typing().named_in(sequence, name);
            sequence.push_written(Bound::Bind {
                name,
                type_: stated,
                mark: None,
                constant,
                value,
            });
        }
        sequence.hold(&mut self.typing(), verdict, members);
        self.count.bound_since(mark);
        Ok(binding)
    }

    /// The rule of a statement reserved in front of the statement in
    /// work: a statement that binds a name, unnamed in the source, whose
    /// value is `part`, an unknown of the scope where the statement
    /// stands, which a part walked later solves (`Check::fill_unknown`).
    /// The name is bound now, so the statements after it are written over
    /// it, and its value is a second unknown of the scope inside it:
    /// whether the name is a binding of the part or a new value is decided
    /// when the part is walked (`settle_reserved`), and nothing can have
    /// opened the value of an unknown that has none. `began` is where the
    /// part's events stand. The answer is the name, whose binder is open
    /// in the writer, and the reservation. O(1) beside the type written.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the unknown is not of the scope of the statement,
    /// and what writing the type back refuses.
    pub fn reserve(
        &mut self,
        sequence: &mut InAttempt<Sequence>,
        part: &Typed,
        began: luminus_rules_use_count::log::Began,
        name: Option<&str>,
    ) -> Result<(Local, Reserved), Refusal> {
        self.counting().began_taken(&began)?;
        self.work.alive(part.attempt())?;
        let type_ = part.type_();
        let stated = self.typing().stated_value(type_, Value::sort(None), &[])?;
        self.typing().room(sequence, 1);
        let sequence = sequence.open(self.work)?;
        let binding = self.machine.values().local(type_);
        self.typing().give_value(sequence.names_mut(), binding)?;
        self.counting().bound_to(binding, None, began.entry());
        let local = binding;
        let at = sequence.next_at();
        let stated = self
            .typing()
            .statement_written(at, stated, Value::sort(None))?;
        let value = self.typing().statement_part(at, 0, part)?;
        let name = name.map(|name| self.writer.builder.name(name));
        let name = self.typing().named_in(sequence, name);
        sequence.push_written(Bound::Bind {
            name,
            type_: stated,
            mark: None,
            constant: false,
            value,
        });
        // The value of the name, until the part decides what it is, which
        // the sequence reads where it ends.
        let (value, term) = self.typing().unknown_here(type_)?;
        sequence.reserves(&mut self.typing(), value);
        let environment = self.writer.environment_now();
        let read = self.working().evaluate(term, environment)?;
        self.machine.values().set_value(local, Some(read));
        // A function whose body holds the statement leans on it until it
        // is settled: a call through the function asks then whether the
        // part gave a new value (`Check::leaned_decided`).
        self.count.leans_on(Leaned::Reserved(value));
        Ok((
            binding,
            Reserved {
                part: part.term(),
                environment: part.environment(),
                value,
                local,
            },
        ))
    }

    /// Decides what the name of a statement reserved in front is, once
    /// its part was walked, by what the walk typed (`WalkGave`): a
    /// binding of the part, a new value, or a binding that leans on
    /// `members`, not decided yet. It spends what the walk gave, and
    /// answers what the sequence of the statement holds of it. O(1)
    /// beside what is known of a new value.
    ///
    /// A new value, as a call that is no term in front of the step's term
    /// gives (`luminus_checker_tokens`, `place_written`), is no term, and
    /// the name has no value; what of `term_given`, the value of the
    /// step's term where that is a term, stands where the name does is
    /// kept on the name (`keep_known`), so a projection of the name is
    /// that part (`luminus_rules_conversion`, `known.rs`).
    ///
    /// # Errors
    ///
    /// `Misplaced` where the part is of another scope than the statement.
    pub fn settle_reserved(
        &mut self,
        reserved: Reserved,
        (gave, term_given): (luminus_rules_use_count::log::WalkGave, Option<Value>),
    ) -> Result<luminus_rules_use_count::log::WalkHeld, Refusal> {
        self.work.alive(gave.attempt())?;
        self.count.walk_spent();
        let held = gave.held();
        let (verdict, members) = (held.verdict(), held.members());
        let local = reserved.local;
        let depth = self.writer.builder.unknown_depth(reserved.value);
        // The binder of the name, the innermost of the scope of the value.
        let name = depth.innermost().ok_or(Wrong::Misplaced)?;
        // The name and the part are each of the type of the name, at
        // which `reserve` made the entry: the statement shows it.
        let shown = self.machine.region()[local].type_();
        let detached = self.writer.builder.detach(depth);
        let term = match verdict {
            // A new value: nothing read the value of the name, which had
            // none, and the value of the name is the name itself.
            Verdict::NoTerm => {
                self.machine.values().set_value(local, None);
                if let Some(given) = term_given {
                    self.keep_known(local, reserved.value, given)?;
                }
                Ok(self.writer.builder.at(name))
            }
            Verdict::Term | Verdict::Undecided => {
                let (term, made) = self.writer.raise(reserved.part, name.outside());
                if let Some(made) = made {
                    self.working().give_part(made, shown, reserved.environment);
                    self.counting()
                        .made_as(made, luminus_rules_block_in_work::entries::MadeAs::Raised);
                }
                Err(term)
            }
        };
        self.writer.builder.attach(detached);
        let term = match term {
            Ok(name) => name,
            Err(part) => self
                .solution_of(reserved.value, part, shown)
                .map_err(Refusal::from)?,
        };
        if verdict == Verdict::Undecided {
            self.typing.lean_binding(local, members);
        }
        self.working()
            .fill_entry(reserved.value, term, Showing::of_type(shown))?;
        self.working()
            .reserved_gave(reserved.value, verdict, members);
        Ok(held)
    }
}

impl<'s> Writing<'_, 's> {
    /// Keeps on a name that has no value what is known of it: its first
    /// field, the step's term of its place, is `given` where each part of
    /// it stands in the scope of `unknown`, the name's place, field by
    /// field, and each part that reads what the place bound is that
    /// projection of the name. Nothing is kept where no part is known.
    /// Each part is checked where it is kept, by writing it in that scope,
    /// so conversion reads what is kept and decides nothing of it
    /// (`luminus_rules_conversion`, `known.rs`). O(the value written back).
    fn keep_known(&mut self, local: Local, unknown: Unknown, given: Value) -> Result<(), Wrong> {
        let name = Value::local(local);
        let first = self.typing().field_of(name, 0)?;
        let Some(known) = self.known_part(given, unknown, first)? else {
            return Ok(());
        };
        let rest = self.typing().field_of(name, 1)?;
        let values = self.machine.values().reserve(2);
        self.machine.values().give(values, 0, known);
        self.machine.values().give(values, 1, rest);
        let known = self.machine.values().tuple(values);
        self.machine.values().keep_known(local, known);
        Ok(())
    }

    /// What of `value` stands in the scope of `unknown`, where `left` is
    /// the projection of the name it is the value of: the value where it
    /// is written there, a tuple field by field, each field not known
    /// that field of `left`; none where no part is known. O(the value
    /// written back), each tuple a level deeper.
    // tidy(as_it_stands): a value forced and not written in scope is known field by field where it is a tuple; any other, one that holds an unknown not solved among them, is left to the name, which stays a true equation
    // tidy(bounded): the tuples of the value, one level of its type each
    fn known_part(
        &mut self,
        value: Value,
        unknown: Unknown,
        left: Value,
    ) -> Result<Option<Value>, Wrong> {
        let value = self.machine.force(self.writer, value)?;
        let written = luminus_rules_typing::layer::attempt(
            self,
            luminus_rules_typing::layer::Kind::Trial,
            |writing| {
                let written = quote(&mut writing.typing(), value, Target::ScopeOf(unknown));
                let end = luminus_rules_typing::layer::End::GiveUp(
                    luminus_rules_typing::layer::Levels::Back,
                );
                (end, written)
            },
        );
        match written {
            Ok(_) => return Ok(Some(value)),
            Err(Escape::Wrong(wrong)) => return Err(wrong),
            Err(Escape::OutOfScope | Escape::Occurs | Escape::Waits(_) | Escape::OtherType) => {}
        }
        let Some(tuple) = value.as_it_stands().tuple() else {
            return Ok(None);
        };
        let fields = self.machine.region()[tuple].fields();
        let count = fields.count();
        let mut parts = Vec::with_capacity(count as usize);
        let mut any = false;
        for field in 0..count {
            let part = self
                .machine
                .region()
                .argument(fields, field)
                .ok_or(Wrong::malformed())?;
            let left_part = self.typing().field_of(left, field)?;
            let known = self.known_part(part, unknown, left_part)?;
            any |= known.is_some();
            parts.push(known.unwrap_or(left_part));
        }
        if !any {
            return Ok(None);
        }
        let values = self.machine.values().reserve(count as usize);
        for (field, part) in (0..).zip(parts) {
            self.machine.values().give(values, field, part);
        }
        Ok(Some(self.machine.values().tuple(values)))
    }

    /// A binding whose value is a call that is a term only where some
    /// members not decided yet are no actions (`Verdict::Undecided`): its
    /// value is set aside, and the name's value is an unknown of the scope
    /// inside it until the end of the block decides those members
    /// (`settle_late`). So no rule opens the value meanwhile: a rule that
    /// needs it waits on the unknown, as on any. The value is not written
    /// as a term until it is decided one: a value that runs a call that is
    /// no term has no term (`language/syntax.md`, Blocks), and a term
    /// written of it now would be owed it where its parts wait. None for
    /// a binding that leans on nothing. O(the frames walked to the
    /// binding's binder).
    ///
    /// # Errors
    ///
    /// `Misplaced` where the writer does not stand where the binding
    /// stands, its binder the innermost open; what evaluating the mention
    /// of the unknown refuses.
    pub fn decide_late(&mut self, local: Local) -> Result<Option<Late>, Refusal> {
        let node = self.machine.region()[local];
        let Some(value) = node.value() else {
            return Ok(None);
        };
        let Some(members) = self.typing.take_leaned(local) else {
            return Ok(None);
        };
        // The name, of the scope inside it, where the unknown stands: the
        // writer stands where the binding stands, its binder the innermost.
        let binder = self.writer.builder.depth().innermost();
        let binder =
            binder.filter(|binder| self.typing().local_level(local, None) == Some(*binder));
        let name = self.writer.builder.at(binder.ok_or(Wrong::Misplaced)?);
        let (unknown, mention) = self.typing().unknown_here(node.type_())?;
        let environment = self.writer.environment_now();
        let read = self.working().evaluate(mention, environment)?;
        self.machine.values().set_value(local, Some(read));
        Ok(Some(Late {
            local,
            members,
            value,
            name,
            unknown,
        }))
    }

    /// Decides a binding set aside by `decide_late`, once the members it
    /// leans on are, each an action where `acts` says, or a statement
    /// reserved in front as what its part gave: the call it binds gives
    /// a new value where one of them is an action, and the name has no
    /// value; otherwise its value is the call, written in the scope of the
    /// unknown. What is not decided then is no action. Solving the unknown
    /// wakes what waited on it. O(what the members lean on) past writing
    /// the value back and giving the entry its value.
    ///
    /// # Errors
    ///
    /// What giving the entry its value refuses (`Check::fill_entry`).
    pub fn settle_late(&mut self, late: Late, acts: &[bool]) -> Result<(), Refusal> {
        let new_value = late
            .members
            .iter()
            .any(|leaned| self.typing().leaned_decided_as(*leaned, acts));
        // The name and its value are each of the type of the binding, at
        // which `decide_late` made the entry: the binding shows it.
        let shown = self.machine.region()[late.local].type_();
        let term = match new_value {
            true => {
                self.machine.values().set_value(late.local, None);
                late.name
            }
            false => {
                let value = commit_if_ok(self, |writing| {
                    quote(
                        &mut writing.typing(),
                        late.value,
                        Target::ScopeOf(late.unknown),
                    )
                })?;
                self.solution_of(late.unknown, value, shown)
                    .map_err(Refusal::from)?
            }
        };
        self.working()
            .fill_entry(late.unknown, term, Showing::of_type(shown))
    }
}

/// A binding set aside until the end of its block (`Check::decide_late`):
/// its name, the members its call leans on, its value, and the name
/// itself as a term of the scope of the unknown that stands for the
/// name's value.
#[derive(Debug)]
#[must_use]
pub struct Late {
    local: crate::value::Local,
    members: Vec<Leaned>,
    value: Value,
    name: Inferable,
    unknown: Unknown,
}

impl Late {
    /// The unknown that stands for the value of the name.
    #[must_use]
    pub fn unknown(&self) -> Unknown {
        self.unknown
    }
}

/// A statement reserved in front of the statement in work
/// (`Check::reserve`): its name, the unknown that stands for its part,
/// and the one that stands for the value of its name.
#[derive(Debug)]
#[must_use]
pub struct Reserved {
    part: Term,
    /// The environment the part was typed in.
    environment: Environment,
    value: Unknown,
    local: crate::value::Local,
}

impl Reserved {
    /// The unknown that stands for the value of the name, by which a
    /// verdict that leans on the statement names it (`Leaned::Reserved`).
    #[must_use]
    pub fn unknown(&self) -> Unknown {
        self.value
    }

    /// The name the statement binds.
    #[must_use]
    pub fn local(&self) -> crate::value::Local {
        self.local
    }
}

/// What stops a term written and checked inside an attempt: an escape of
/// its writing, or a refusal of its check.
pub(crate) enum Unwritten {
    Escape(Escape),
    Refused(Refusal),
}

impl Unwritten {
    /// What a writer answers of it: an escape that is a fault of the
    /// check is refused, and any other is answered.
    ///
    /// # Errors
    ///
    /// The refusal.
    pub(crate) fn answer<T>(written: Result<T, Unwritten>) -> Result<Result<T, Escape>, Refusal> {
        match written {
            Ok(written) => Ok(Ok(written)),
            Err(Self::Escape(Escape::Wrong(wrong))) => Err(wrong.into()),
            Err(Self::Escape(
                other
                @ (Escape::OutOfScope | Escape::Occurs | Escape::Waits(_) | Escape::OtherType),
            )) => Ok(Err(other)),
            Err(Self::Refused(refusal)) => Err(refusal),
        }
    }
}
