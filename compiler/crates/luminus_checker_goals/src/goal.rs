//! A goal as a decider sees it (`language/proofs.md`, Decided holes):
//! the type to be proved, a type a rule asked of a value
//! (`Check::as_type`), so a goal no rule typed is refused where it is
//! made and never asked; the binders of a function type opened as its
//! hypotheses; the hole its proof stands in; and, where it is a branch of
//! a proof by cases, what the branch holds (`Within`).
//!
//! A decider reads its hypotheses through the goal (`Goal::hypotheses`,
//! `facts_of_head`), and a goal looked for in scope that no procedure
//! takes is a hypothesis whose type is the goal as it stands
//! (`Goal::hypothesis_of`; syntax.md, A proposition left out), which a
//! decider of a goal form asks first, so a part and a condition of a
//! rule are answered as a hole of the statement is by the stage of a
//! proposition left out (Lean's simp discharges a side goal by
//! `dischargeUsingAssumption?` first, `Simp/Rewrite.lean`). The
//! arithmetic and the closure read every hypothesis themselves.
//!
//! **A part of a goal** (`Goal::part`) is a goal that holds its
//! hypotheses (`Within`), asked of the driver again through the door it
//! sets (`DriverAbove`), the one way a decider reaches it: its locals are not
//! in the scope of the hole, so nothing there is a hole of its own. A
//! part of function type is decided under its binders, each a
//! hypothesis, and its proof is the function of them over a sequence of
//! its own steps. A decider that builds a value asks a part through
//! `Goal::named_part`: its proof is a step named by a local, which the
//! value holds. The budget of the question in work is spent through the
//! goal (`budget`).
//!
//! Time: the hypotheses of the scope, read once a part (O(them)), each
//! set aside where its proof holds the hole, O(the proof). Space: the
//! hypotheses.

use luminus_checker_asking::view::HoldsAsking;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::Nesting;
use luminus_rules::TypingReads;
use luminus_rules::{ConversionReads, HoldsConverting};
use std::rc::Rc;

use luminus_rules::terms::Unknown;
use luminus_rules::{Expected, Local, ProofPart, ProofStep, Value};

use crate::answer::ConditionAnswer;
use crate::answer::{Answer, Proof, Quietly};
use crate::conditions_kept::KeptCondition;
use crate::view::Searching;
use luminus_checker_asking::unify::ScopeEntered;
use luminus_checker_asking::unify::{Fact, Own};
use luminus_checker_state::checker::Stopping;
use luminus_names::names::Place;

/// A split a decider names for a proof by cases (`cases.rs`), which may
/// prove where the decider did not.
#[derive(Clone, Copy)]
pub enum Split {
    /// A variable a call waits on by a `match` whose every case computes
    /// to another constructor head, the call being equal to a value of
    /// one of those heads (`language/proofs.md`, Decided equality,
    /// Inversion): every case but one is refuted by disjointness, so the
    /// split is taken whatever splits it comes from.
    Inverted(Local),
    /// Two numbers that would make two calls one, which the arithmetic
    /// neither proves equal nor apart (`language/proofs.md`, Two
    /// procedures): split on the decision of their equation, as theory
    /// combination splits a disjunction of equalities.
    Equality {
        of: Value,
        left: Value,
        right: Value,
    },
    /// The condition of a rule of computation the decider neither proved
    /// nor refuted (`conditional.rs`), a goal: split on its decision, so
    /// that the rule, or the rule of the opposite condition, is read in
    /// each branch.
    Condition(Value),
}

/// The hypotheses of a scope a hole that waited kept, each its proof and
/// its type.
pub type Given = Rc<[(Value, Value)]>;

/// Which hypotheses a goal sets aside: none, those whose proof holds the
/// hole, or those too whose proof may come to hold it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Aside {
    None,
    Holds,
    HoldsOrMay,
}

/// A goal as a decider sees it: the result where it was a function type,
/// its binders opened as hypotheses.
pub struct Goal<'g> {
    own: &'g Own,
    /// A type a rule asked of a value (`Check::as_type`): a goal no rule
    /// typed is no goal.
    type_: Expected,
    /// The binders opened, one run for each function type in turn.
    parameters: Vec<Vec<luminus_rules::ProofBinder>>,
    at: Place,
    /// The hypotheses of the scope a hole that waited kept.
    given: Option<Given>,
    aside: Aside,
    /// Where the goal is a branch of a proof by cases: what the branch
    /// holds (`cases.rs`).
    within: Option<Rc<Within>>,
}

/// What a part of a goal is asked of: the whole driver, or the
/// procedures alone (`Goal::part_of_procedures`).
#[derive(Clone, Copy)]
pub enum Whole {
    Driver,
    Procedures,
}

/// The one way from a decider back up to the driver of deciders, which
/// asks it again: a decider asks a part of its goal, and the closure of
/// decided equality asks a goal of the arithmetic from hypotheses it
/// gives. The driver sets it where the search's part is made
/// (`driver.rs`, `DRIVER_ABOVE`), and it never changes; a decider reads
/// it through the part (`SearchKept::driver_above`), so it names no
/// item of the driver. Each is one call through a pointer.
#[derive(Clone, Copy)]
#[expect(
    clippy::type_complexity,
    reason = "the two signatures of the driver a decider calls, each written once, here"
)]
pub struct DriverAbove {
    /// A part of a goal, `type_`, under what `within` holds: the goal
    /// its head reaches asked of what `whole` says.
    pub part: fn(
        check: &mut Searching<'_, '_>,
        goal: &Goal<'_>,
        type_: Value,
        within: Within,
        whole: Whole,
    ) -> Stopping<Answer>,
    /// A goal decided quietly from the hypotheses given alone, which
    /// reads no scope: its proof, or none.
    pub from_hypotheses: fn(
        check: &mut Searching<'_, '_>,
        goal: Value,
        hypotheses: &[(Value, Value)],
    ) -> Stopping<Quietly>,
}

/// The answer of a part, its proof a step of `steps` that names it: the
/// local that names it, or what was answered where it is not proved.
// tidy(waits carried): passes: a wait passes up with the answers that are no proof
fn named(
    check: &mut luminus_rules::Check<'_>,
    type_: Value,
    answer: Answer,
    steps: &mut Vec<ProofStep>,
) -> Result<Value, Answer> {
    match answer {
        Answer::Proved(proof) => Ok(named_proof(check, type_, proof, steps)),
        other @ (Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => Err(other),
    }
}

/// A proof of `type_` placed as a step of `steps` that names it: the
/// local that names it.
pub fn named_proof(
    check: &mut luminus_rules::Check<'_>,
    type_: Value,
    proof: Proof,
    steps: &mut Vec<ProofStep>,
) -> Value {
    let value = proof.placed(steps);
    let named = check.writing().proof_binder(type_);
    steps.push(ProofStep {
        type_: ProofPart::Value(type_),
        value,
        names: Some(named),
    });
    Value::local(named)
}

/// The formers of the splits a variable a split made comes from, each as
/// the hypotheses are kept by head (`luminus_checker_asking`, `unify.rs`, `head_of`).
type Ancestry = Rc<[(usize, u32)]>;

/// What a branch of a proof by cases holds: every hypothesis there, the
/// variables the splits made, each with the formers of the splits it
/// comes from, and the values taken over by a variable on the way.
#[derive(Clone)]
pub struct Within {
    pub hypotheses: Vec<(Value, Value)>,
    pub made: Vec<(Local, Ancestry)>,
    pub taken: Vec<Value>,
    /// Whether the facts of the atoms read are found by cases on this
    /// path already (`cases.rs`, `bounded`).
    pub bounded: bool,
    /// The propositions split on by their decision, on this path
    /// (`Split::Equality`, `Split::Condition`).
    pub decided: Vec<Value>,
    /// The hypothesis whose cases this path stands in, by its place
    /// among `hypotheses` (`cases.rs`, Each hypothesis alone): under it
    /// the goal and that hypothesis are split, and no other hypothesis.
    pub alone: Option<usize>,
}

impl<'g> Goal<'g> {
    /// A goal the driver opened where its hole stands: `type_`, under the
    /// binders opened, of the hypotheses `given` or of the scope, none in
    /// a branch of cases.
    pub fn opened(
        own: &'g Own,
        type_: Expected,
        parameters: Vec<Vec<luminus_rules::ProofBinder>>,
        at: Place,
        given: Option<Given>,
        aside: Aside,
    ) -> Goal<'g> {
        Goal {
            own,
            type_,
            parameters,
            at,
            given,
            aside,
            within: None,
        }
    }
}

impl Goal<'_> {
    /// A part of the goal, `type_`, decided under its hypotheses and
    /// `more`: a part of its proof, asked of the driver (`proved`), with
    /// no hole of its own.
    pub fn part(
        &self,
        check: &mut Searching<'_, '_>,
        type_: Value,
        more: &[(Value, Value)],
    ) -> Stopping<Answer> {
        let bounded = self.within().is_some_and(|within| within.bounded);
        self.part_asked(check, type_, more, bounded, Whole::Driver)
    }

    /// A part of the goal, as `part`, its proof a step of `steps` that
    /// names it: the local that names it, which a value the decider
    /// builds may hold, or what was answered where it is not proved.
    pub fn named_part(
        &self,
        check: &mut Searching<'_, '_>,
        type_: Value,
        more: &[(Value, Value)],
        steps: &mut Vec<ProofStep>,
    ) -> Stopping<Result<Value, Answer>> {
        let answer = self.part(check, type_, more)?;
        Ok(named(&mut check.checker.rules, type_, answer, steps))
    }

    /// The answer kept for `condition` where one holds for this goal
    /// (`conditions_kept.rs`): of its head, its refinement in force and its
    /// hypotheses the beginning of the goal's, the condition converting
    /// with it where the walk stands. What a goal reads of its scope is
    /// the list of its hypotheses, each a proof and its type, so an
    /// answer found under hypotheses since used up, given back or left
    /// with their block does not begin the list of a later goal. The
    /// goal's hypotheses are read once, O(the scope), where an answer of
    /// the head stands in force, and compared with each such answer's,
    /// O(the hypotheses it was found under); an answer kept by the same
    /// goal shares its hypotheses, and compares in O(1).
    pub fn answer_kept(
        &self,
        check: &mut Searching<'_, '_>,
        condition: Value,
    ) -> Stopping<Option<ConditionAnswer>> {
        if check.searching.conditions.len() == 0 {
            return Ok(None);
        }
        let head = luminus_checker_asking::unify::head_of(&mut check.asking(), condition)?;
        let candidates: Vec<(usize, Value, Given, Option<ScopeEntered>)> = check
            .searching
            .conditions
            .of_head(head)
            .filter(|(_, kept)| check.checker.rules.in_force(kept.refinement))
            .map(|(place, kept)| {
                let of_the_statement = check.searching.conditions.of_the_statement(place);
                let scope = of_the_statement.then_some(kept.scope);
                (place, kept.condition, kept.hypotheses.clone(), scope)
            })
            .collect();
        let mut asking: Option<Given> = None;
        for (place, before, hypotheses, scope) in candidates {
            let asking = match &asking {
                Some(asking) => asking,
                None => asking.insert(self.hypotheses(check)?.into()),
            };
            if !Rc::ptr_eq(asking, &hypotheses) && !asking.starts_with(&hypotheses) {
                continue;
            }
            if let Some(scope) = scope
                && !luminus_checker_asking::unify::scope_begins_with(
                    &mut check.asking(),
                    self.own,
                    scope,
                )?
            {
                continue;
            }
            if before == condition || check.asking().converts_where_it_stands(before, condition)? {
                return Ok(Some(check.searching.conditions.at(place).answer.clone()));
            }
        }
        Ok(None)
    }

    /// Keeps the answer of `condition` asked of this goal at the innermost
    /// level, where it names no local made since that level began
    /// (`conditions_kept.rs`). O(the condition), and the goal's
    /// hypotheses.
    pub fn keep_answer(
        &self,
        check: &mut Searching<'_, '_>,
        condition: Value,
        answer: ConditionAnswer,
    ) -> Stopping<()> {
        let Some(locals) = check.searching.conditions.level_begins_after() else {
            return Ok(());
        };
        if check
            .checker
            .rules
            .converting()
            .names_local_made_since(condition, locals)?
        {
            return Ok(());
        }
        let head = luminus_checker_asking::unify::head_of(&mut check.asking(), condition)?;
        let hypotheses = self.hypotheses(check)?.into();
        let scope = luminus_checker_asking::unify::scope_entered(&mut check.asking(), self.own)?;
        let refinement = check.checker.rules.converting().refinement();
        check.searching.conditions.keep(KeptCondition {
            head,
            condition,
            hypotheses,
            refinement,
            scope,
            answer,
        });
        Ok(())
    }

    /// A part of the goal asked of the procedures alone: the decider of
    /// its head and the rules the library states of the head, with no
    /// contradiction in scope and no cases. A condition of a rule that
    /// has a decision is asked so (`conditional.rs`): where the
    /// procedures neither prove nor refute it, the goal is split on its
    /// decision, which every case the part would split on lies under.
    pub fn part_of_procedures(
        &self,
        check: &mut Searching<'_, '_>,
        type_: Value,
    ) -> Stopping<Answer> {
        let bounded = self.within().is_some_and(|within| within.bounded);
        self.part_asked(check, type_, &[], bounded, Whole::Procedures)
    }

    /// A part of the goal, as `part`, where `bounded` says the facts of
    /// its atoms are found by cases already.
    pub fn part_bounded(
        &self,
        check: &mut Searching<'_, '_>,
        type_: Value,
        more: &[(Value, Value)],
        bounded: bool,
    ) -> Stopping<Answer> {
        self.part_asked(check, type_, more, bounded, Whole::Driver)
    }

    /// A part of the goal, asked of what `whole` says.
    fn part_asked(
        &self,
        check: &mut Searching<'_, '_>,
        type_: Value,
        more: &[(Value, Value)],
        bounded: bool,
        whole: Whole,
    ) -> Stopping<Answer> {
        let mut hypotheses = self.hypotheses(check)?;
        hypotheses.extend_from_slice(more);
        let (made, taken, decided, alone) = match self.within() {
            Some(within) => (
                within.made.clone(),
                within.taken.clone(),
                within.decided.clone(),
                within.alone,
            ),
            None => (Vec::new(), Vec::new(), Vec::new(), None),
        };
        let within = Within {
            hypotheses,
            made,
            taken,
            bounded,
            decided,
            alone,
        };
        check.nested(|check| {
            // A part of function type is decided under its binders, each
            // a hypothesis there (`language/proofs.md`, Under parameters).
            if luminus_checker_asking::shapes::kind(
                &mut check.asking(),
                luminus_checker_asking::shapes::Stands::AsItStands,
                type_,
            )? == luminus_checker_asking::shapes::Kind::FunctionType
            {
                let weak = check.checker.rules.converting().weak_head(type_)?;
                return self.under_binders(check, weak, within, whole);
            }
            // A goal in work further out, in this scope, is that
            // question (`conditional.rs`, Rules of a goal).
            if crate::in_work::asked_further_out(check, type_, &within.hypotheses)? {
                return Ok(Answer::NotMine);
            }
            let driver_above = check.searching.driver_above();
            (driver_above.part)(check, self, type_, within, whole)
        })
    }

    /// A part of function type: its binders opened as new variables, each
    /// a hypothesis, its result a part under them; the proof the function
    /// of the binders whose body is the result's proof.
    // tidy(waits carried): passes: a wait passes up unchanged
    fn under_binders(
        &self,
        check: &mut Searching<'_, '_>,
        type_: Value,
        mut within: Within,
        whole: Whole,
    ) -> Stopping<Answer> {
        let mut telescope = check.checker.rules.converting().telescope(type_)?;
        let kind = check
            .checker
            .rules
            .converting()
            .telescope_kind(&telescope)?;
        let signs = check.checker.rules.converting().signature(&telescope)?;
        let mut binders = Vec::with_capacity(telescope.count() as usize);
        for position in 0..telescope.count() as usize {
            let binder = check.checker.rules.converting().parameter(&telescope)?;
            let local = check.checker.rules.writing().proof_binder(binder);
            luminus_checker_asking::unify::give_fitted(
                &mut check.asking(),
                &mut telescope,
                Value::local(local),
            )?;
            within.hypotheses.push((Value::local(local), binder));
            let mark = signs.get(position).and_then(|sign| sign.mark);
            binders.push((local, ProofPart::Value(binder), mark));
        }
        let result = check.checker.rules.converting().result(&telescope)?;
        let as_type = check.typing().as_type(type_)?;
        let part = self.branch(as_type, within);
        let bounded = part.within().is_some_and(|within| within.bounded);
        Ok(match part.part_asked(check, result, &[], bounded, whole)? {
            Answer::Proved(proof) => Answer::Proved(Proof {
                steps: Vec::new(),
                result: ProofPart::Function {
                    kind,
                    binders,
                    body: Box::new(ProofPart::Sequence {
                        steps: proof.steps,
                        result: Box::new(proof.result),
                    }),
                },
            }),
            other @ (Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => other,
        })
    }

    /// What is to be proved.
    pub fn type_(&self) -> Value {
        self.type_.type_()
    }

    /// Where the hole stands in the source.
    pub fn at(&self) -> Place {
        self.at
    }

    /// The hole the proof stands in.
    pub fn hole(&self) -> Unknown {
        self.own.unknown()
    }

    /// What the branch the goal stands in holds, where it is a branch of
    /// a proof by cases.
    pub fn within(&self) -> Option<&Within> {
        self.within.as_deref()
    }

    /// The goal of a branch of a proof by cases: `type_` under what
    /// `within` holds, a part of this goal's proof.
    pub fn branch(&self, type_: Expected, within: Within) -> Goal<'_> {
        Goal {
            own: self.own,
            type_,
            parameters: Vec::new(),
            at: self.at,
            given: None,
            aside: self.aside,
            within: Some(Rc::new(within)),
        }
    }

    /// The binders opened, one run for each function type in turn, as
    /// the proof is written under them (`Check::solve_proof`).
    pub fn binders_opened(&self) -> &[Vec<luminus_rules::ProofBinder>] {
        &self.parameters
    }

    /// The same goal at another type: what is to be proved, with the
    /// hypotheses, the binders and the branch it stands in.
    pub fn at_type(&self, type_: Expected) -> Goal<'_> {
        Goal {
            own: self.own,
            type_,
            parameters: self.parameters.clone(),
            at: self.at,
            given: self.given.clone(),
            aside: self.aside,
            within: self.within.clone(),
        }
    }

    /// The binders of a goal of function type, opened, each its variable,
    /// its type and its mark, outermost first.
    pub fn parameters(&self) -> impl DoubleEndedIterator<Item = &luminus_rules::ProofBinder> {
        self.parameters.iter().flatten()
    }

    /// The variables the search made for a goal, which are no names of
    /// the scope: the binders it opened, then, where it is a branch of a
    /// proof by cases, the proof of each hypothesis of the branch as made
    /// (a variable, or a path of one, which names none) and the fields
    /// the splits made. Each once, in that order. O(them).
    ///
    /// # Errors
    ///
    /// A fault where the proof of a hypothesis is an unknown.
    pub fn opened_variables(&self) -> Stopping<Vec<luminus_rules::Local>> {
        let mut opened: Vec<luminus_rules::Local> =
            self.parameters().map(|&(local, _, _)| local).collect();
        if let Some(within) = self.within() {
            let mut seen: luminus_structures::Set<luminus_rules::Local> =
                opened.iter().copied().collect();
            let mut branch = Vec::new();
            for &(proof, _) in &within.hypotheses {
                branch.extend(proof.as_it_stands_or_fault()?.local());
            }
            branch.extend(within.made.iter().map(|&(local, _)| local));
            for local in branch {
                if seen.insert(local) {
                    opened.push(local);
                }
            }
        }
        Ok(opened)
    }

    /// The hypotheses of the scope, or those a hole that waited kept,
    /// with none set aside: what a hole that waits keeps.
    // tidy(decides hypotheses_in_scope): the one answer: the hypotheses of a goal asked where its
    // hole stands
    pub fn scope(&self, check: &mut Searching<'_, '_>) -> Stopping<Vec<(Value, Value)>> {
        if let Some(within) = &self.within {
            return Ok(within.hypotheses.clone());
        }
        let mut found = match &self.given {
            Some(given) => given.to_vec(),
            None => {
                luminus_checker_asking::unify::hypotheses_in_scope(&mut check.asking(), self.own)?
            }
        };
        if self.aside != Aside::None {
            let hole = self.hole();
            let mut kept = Vec::with_capacity(found.len());
            for (proof, type_) in found {
                let set_aside = match danger(&mut check.checker.rules, proof, hole)? {
                    Danger::Holds => true,
                    Danger::May(_) => self.aside == Aside::HoldsOrMay,
                    Danger::None => false,
                };
                if !set_aside {
                    kept.push((proof, type_));
                }
            }
            found = kept;
        }
        Ok(found)
    }

    /// Every hypothesis of the goal, each its proof and its type: those
    /// of the scope, outermost first, then the binders opened.
    pub fn hypotheses(&self, check: &mut Searching<'_, '_>) -> Stopping<Vec<(Value, Value)>> {
        let mut found = self.scope(check)?;
        found.extend(
            self.parameters()
                .map(|&(local, type_, _)| (Value::local(local), type_)),
        );
        Ok(found)
    }

    /// The innermost hypothesis of the goal whose type is `asked` as it
    /// stands: of those the goal holds (`hypotheses`), every one, since
    /// one may compute to `asked` under another head, as `Filled(a)` of
    /// an array to the `FilledCells` of its cells. O(the hypotheses of the
    /// goal), each one comparison as it stands.
    pub fn hypothesis_of(
        &self,
        check: &mut Searching<'_, '_>,
        asked: Value,
    ) -> Stopping<Option<Value>> {
        for (proof, type_) in self.hypotheses(check)?.into_iter().rev() {
            if check.asking().converts_where_it_stands(type_, asked)? {
                return Ok(Some(proof));
            }
        }
        Ok(None)
    }

    /// The facts whose type has the head `head`, or is a function type
    /// whose result has it, innermost first (`luminus_checker_asking`, `unify.rs`, `facts_of_head`):
    /// the binders opened, then those of the scope.
    pub fn facts_of_head(
        &self,
        check: &mut Searching<'_, '_>,
        head: (usize, u32),
    ) -> Stopping<Vec<Fact>> {
        let mut found = Vec::new();
        if let Some(within) = &self.within {
            for &(proof, type_) in within.hypotheses.iter().rev() {
                if luminus_checker_asking::unify::head_of(&mut check.asking(), type_)? == Some(head)
                {
                    found.push((proof, type_));
                }
            }
            return Ok(found);
        }
        for &(local, type_, _) in self.parameters().rev() {
            if luminus_checker_asking::unify::head_of(&mut check.asking(), type_)? == Some(head) {
                found.push((Value::local(local), type_));
            }
        }
        for fact in
            luminus_checker_asking::unify::facts_of_head(&mut check.asking(), self.own, head)?
        {
            if self.aside != Aside::None
                && !matches!(
                    danger(&mut check.checker.rules, fact.0, self.hole())?,
                    Danger::None
                )
            {
                continue;
            }
            found.push(fact);
        }
        Ok(found)
    }
}

/// The budgets of the question in work, which the driver made where it
/// asked the outermost goal (`run`) and no one else makes: every goal is
/// asked inside it, so whoever holds a goal spends them.
// tidy(decides question_budget): the budget, through the goal asked
pub fn budget<'c>(
    check: &'c mut Searching<'_, '_>,
    _: &Goal<'_>,
) -> Stopping<&'c mut crate::view::QuestionBudget> {
    check
        .searching
        .question_budget
        .as_mut()
        .ok_or_else(|| luminus_rules::Wrong::malformed().into())
}

/// What a proof is to the hole it would stand in.
pub enum Danger {
    /// It holds the hole: the term would hold itself.
    Holds,
    /// It holds an unknown not solved yet whose scope goes on from the
    /// hole's, so that the hole may stand in its solution, as the name of
    /// a statement reserved in front of the call the hole is an argument
    /// of: known once that unknown is solved.
    May(Unknown),
    None,
}

/// What a proof is to a hole. O(the proof).
pub fn danger(
    check: &mut luminus_rules::Check<'_>,
    proof: Value,
    hole: Unknown,
) -> Stopping<Danger> {
    let held = check.converting().unknowns_left(proof)?;
    if held.contains(&hole) {
        return Ok(Danger::Holds);
    }
    Ok(
        match held.iter().find(|&&met| check.scope_within(hole, met)) {
            Some(&on) => Danger::May(on),
            None => Danger::None,
        },
    )
}
