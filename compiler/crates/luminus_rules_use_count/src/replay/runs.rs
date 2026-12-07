//! What runs, as the replay finds it (rule 6 of Rules, `action.rs`; the
//! positions of `language/theory.md`, Counting).
//!
//! **Reasons.** Each reason a mention or a call gives the member in work
//! to be an action is kept where code runs, with the member whose
//! function stands around it where that is not the member in work. A
//! call that leans on a member not decided yet, where nothing runs, is
//! told to whoever runs the rules.
//!
//! **Where nothing runs.** A call that is no term, an action called in a
//! tracked function, and an erased function where it would run are
//! refused; so is what may not end where nothing runs.
//!
//! **What a `match` looks at.** A `match` that runs takes apart a value
//! the program holds, with a tag where several constructors fit
//! (`taken`). One on a value out of the program whose own value is out
//! of the program too, a value nothing keeps or a token, runs where its
//! branches run: it is kept until they end, and refused where something
//! in them runs, a value in the program used once, a new value a
//! function that runs makes, or what may not end (`runs_here`); a move
//! of tokens runs nothing. So a `match` the search for tokens writes, whose
//! branches give tokens, is read as any other. A `match` on a constant
//! is decided in each copy.
//!
//! Time: O(1) for each event, beside the constructors that fit a subject,
//! asked once where the answer matters. Space: the members around, and
//! the subjects that are a constant.

use crate::constant::CountReads;
use luminus_terms::Member;

use super::{Analysis, At, Entered, Paths, Rule, Using};
use crate::layer::Counting;
use crate::log::{Event, SubjectKind};
use luminus_rules_block_in_work::run::FaultKind;
use luminus_rules_block_in_work::run::Spot;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::class::Held;
use luminus_structures::Set;

pub(super) struct Runs {
    /// The members whose functions stand around this point.
    members: Vec<Member>,
    /// A `match` on a value out of the program where a value out of the
    /// program flows, until its branches end: how many `match`es stood
    /// around it, and where it stands. It runs nothing where its
    /// branches run nothing, and is refused where one runs.
    ghost_match: Option<(usize, Spot)>,
    /// The subjects, by their event, that are a constant: a `match` on
    /// one is decided in each copy, whatever the class of its type.
    // tidy(table): no answer: the subjects that are a constant, in one replay of a log
    decided: Set<u32>,
}

impl Runs {
    pub(super) fn new() -> Self {
        Self {
            members: Vec::new(),
            ghost_match: None,
            decided: Set::default(),
        }
    }

    /// Says that what stands here runs: a `match` on a value out of the
    /// program around it, where a value out of the program flows, looks
    /// at a value that is not there. The answer is where that `match`
    /// stands.
    fn runs_here(&mut self, paths: &Paths) -> Option<Spot> {
        match self.ghost_match {
            Some((depth, place)) if paths.matches.len() > depth => {
                self.ghost_match = None;
                Some(place)
            }
            _ => None,
        }
    }
}

impl<'s> Analysis<'s> for Runs {
    fn left(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        blamed: &mut Spot,
        events: &[Event],
        entered: Entered,
    ) -> Rule<()> {
        if let Some(At::Taken { event } | At::Opened { event }) = entered.at {
            self.taken(check, paths, blamed, events, event)?;
        }
        Ok(())
    }

    fn used(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        _blamed: &mut Spot,
        _events: &[Event],
        using: &Using,
    ) -> Rule<()> {
        // A value in the program used once used here runs; a token used
        // here runs nothing.
        if paths.binders[using.binder as usize].held == Held::Linear
            && let Some(at) = self.runs_here(paths)
        {
            check
                .count
                .faults_mut()
                .fault_at(at, FaultKind::NothingToLookAt, None, None);
        }
        if !paths.before_constant(using.binder)
            && let Some(At::Taken { event }) = using.base
            && check.is_constant(using.local)
        {
            // A `match` on a constant is decided in each copy.
            self.decided.insert(event);
        }
        Ok(())
    }

    fn called(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        _blamed: &mut Spot,
        events: &[Event],
        index: usize,
    ) -> Rule<()> {
        let Event::Call {
            erased,
            checked,
            no_term,
            runs_action,
            runs,
            place,
            ..
        } = events[index]
        else {
            return Err(Wrong::malformed().into());
        };
        // A call that runs and is a term asks nothing here.
        if !erased && !checked && !no_term {
            return Ok(());
        }
        // A new value made here by a function that runs runs; a move,
        // the call of a tracked function, runs nothing.
        if no_term
            && runs
            && !paths.erased()
            && let Some(at) = self.runs_here(paths)
        {
            check
                .count
                .faults_mut()
                .fault_at(at, FaultKind::NothingToLookAt, None, None);
        }
        match paths.flow() {
            _ if no_term && !paths.here().new_value_stands() => {
                check.count.faults_mut().fault_at(
                    place,
                    FaultKind::NoTermWhereNothingRuns,
                    None,
                    None,
                );
            }
            _ if paths.tracked() && runs_action => {
                check.count.faults_mut().fault_at(
                    place,
                    FaultKind::NoTermWhereNothingRuns,
                    None,
                    None,
                );
            }
            Some(At::Once { .. } | At::Copied | At::Result) if erased => {
                check
                    .count
                    .faults_mut()
                    .fault_at(place, FaultKind::ErasedFunctionRuns, None, None);
            }
            _ => {}
        }
        Ok(())
    }

    fn branches_end(&mut self, paths: &Paths, _returning: u32) {
        // A `match` on a value out of the program whose branches ran
        // nothing ran nothing.
        if self
            .ghost_match
            .is_some_and(|(depth, _)| paths.matches.len() <= depth)
        {
            self.ghost_match = None;
        }
    }

    fn event(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        blamed: &mut Spot,
        events: &[Event],
        index: usize,
    ) -> Rule<()> {
        match events[index] {
            Event::ErasedMention { place } => {
                if let Some(Some(At::Once { .. } | At::Copied | At::Result)) =
                    paths.entered.last().map(|entered| entered.at)
                {
                    check.count.faults_mut().fault_at(
                        place,
                        FaultKind::ErasedFunctionRuns,
                        None,
                        None,
                    );
                }
            }
            Event::Reason(reason) => {
                if paths.here().compiled() {
                    let member = self.members.last().copied();
                    check.count.replayed_mut().reasons.push((member, reason));
                }
            }
            Event::Member(member) => self.members.push(member),
            Event::EndMember => {
                self.members.pop();
            }
            Event::MayNotEnd { place } => {
                if paths.here().nothing_runs() {
                    // What follows and says no place of its own is blamed
                    // here.
                    *blamed = place;
                    check.count.faults_mut().fault_at(
                        place,
                        FaultKind::MayNotEndErased,
                        None,
                        None,
                    );
                } else if let Some(at) = self.runs_here(paths) {
                    // What may not end runs: erased with the `match`
                    // around it, the code would go on where the branch
                    // does not.
                    check
                        .count
                        .faults_mut()
                        .fault_at(at, FaultKind::NothingToLookAt, None, None);
                    *blamed = place;
                }
            }
            Event::Leans { start, end, place } if paths.erased() => {
                for at in start..end {
                    let member = check.count.leans()[at as usize];
                    check.count.lean(member, place);
                }
            }
            Event::Nothing
            | Event::Holding
            | Event::HoldsNothing
            | Event::EnterHeld { .. }
            | Event::EnterResult { .. }
            | Event::EnterConstant { .. }
            | Event::EnterSubject { .. }
            | Event::Leave
            | Event::Bind { .. }
            | Event::Use { .. }
            | Event::Begins
            | Event::Front { .. }
            | Event::EndFront
            | Event::Copy { .. }
            | Event::Call { .. }
            | Event::Look { .. }
            | Event::Leans { .. }
            | Event::Function { .. }
            | Event::EndFunction { .. }
            | Event::Branches
            | Event::Branch
            | Event::Unreached
            | Event::JoinEnds { .. }
            | Event::JoinCalled { .. }
            | Event::GivenBack { .. }
            | Event::Refine { .. }
            | Event::EndBranch { .. }
            | Event::EndBranches
            | Event::Oblige(..)
            | Event::Part { .. } => {}
        }
        Ok(())
    }
}

impl Runs {
    /// The end of a subject taken apart: how it is held, for its fields,
    /// and whether a `match` that runs may look at it.
    fn taken<'s>(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        blamed: &mut Spot,
        events: &[Event],
        event: u32,
    ) -> Rule<()> {
        let Event::EnterSubject { kind, place, .. } = events[event as usize] else {
            return Err(Wrong::malformed().into());
        };
        let (type_, mut constructors, environment) = match kind {
            // The tag of a value in a cell is in the cell: a `match` on it
            // looks at it there.
            SubjectKind::Taken { in_cell, .. } if in_cell.reads() => return Ok(()),
            SubjectKind::Taken {
                type_,
                constructors,
                environment,
                ..
            } => (type_, constructors, environment),
            SubjectKind::Opened { type_ } => (type_, 1, None),
            SubjectKind::Callee { .. }
            | SubjectKind::Project { .. }
            | SubjectKind::Held { .. }
            | SubjectKind::Computed { .. } => return Err(Wrong::malformed().into()),
        };
        // How the engine found it held (`Check::subject_held`).
        let &(own, held) = paths.subjects.get(&event).ok_or(Wrong::malformed())?;
        let erased = paths.runs_nothing_taking(own);
        // The constructors that fit counted, and those a default branch
        // stood for: where the answer matters, each is asked whether it
        // fits and can be built, once.
        let mut counted = false;
        let mut count = |check: &mut Counting<'_, 's>, constructors: &mut u32| -> Rule<()> {
            if let (false, true, Some(environment)) = (counted, *constructors > 1, environment) {
                *constructors = check.fitting(type_, environment)?;
                counted = true;
            }
            Ok(())
        };
        // One on a value out of the program whose value is out of it too
        // runs where its branches do, which is known when they are read.
        if paths.flow().is_some_and(At::out_of_program) && own == Held::Ghost && !paths.tracked() {
            count(check, &mut constructors)?;
            if constructors > 1 {
                self.ghost_match = Some((paths.matches.len(), place));
            }
        }
        let in_program = matches!(held, Held::Free | Held::Linear);
        // A value in the program of a type with no tag is taken apart as
        // one out of it: no tag tells its constructors apart.
        let untagged = in_program && constructors > 1 && !check.tagged(type_)?;
        let asked = (!in_program || untagged) && !erased && !paths.tracked();
        if asked {
            count(check, &mut constructors)?;
        }
        if constructors > 1 && asked && !self.decided.contains(&event) {
            *blamed = place;
            check
                .count
                .faults_mut()
                .fault_at(place, FaultKind::NothingToLookAt, None, None);
            // A value out of the program: its type says why.
            if !in_program && let Some(fault) = check.count.faults_mut().last_mut() {
                fault.type_ = Some(type_);
            }
        }
        Ok(())
    }
}
