//! The rule of a hole the checker decided (`language/proofs.md`,
//! Proofs, The `decided` term). The term is closed: its goal is a function
//! type that reads nothing of the scope, typed where no local is visible,
//! whose first binders are the locals the proof reads and whose others are
//! its hypotheses, each at the type the reading read it at; its result is
//! what is proved. The goal is the rule's one part (`parts.rs`). The rule
//! opens the goal's binders, each a new variable,
//! reads the type of each hypothesis as a fact, and the certificate
//! refutes what those types and the result read (`reading.rs`,
//! `certificate.rs`). Every hypothesis must be read: those whose
//! statements a step of the certificate names (`certificate.rs`, `Read`;
//! `Reading::named`), or the facts that first answer a part of a
//! judgment's walk, and a hypothesis no step reads is refused (`Unread`,
//! `asked.rs`). A goal of a judgment read off a type (`Objective`,
//! `Splits`, `Capturable`, `NoSize`, `Plain`, `NoMask`) has no
//! certificate: the type is read again with the types of the hypotheses
//! as the facts (`judgment.rs`), each an instance `J(X)` that holds at a
//! part converting with `X` or the fact of a premise, and each must hold
//! where the walk asks. The term stands where nothing runs.
//!
//! Since the term is closed, a substitution at its site, a value given to
//! a local it was read over, reaches only what it is applied to, never
//! the problem the certificate was made for: the problem is read over the
//! goal's own variables wherever the term is written. Its value is a
//! proof nothing opens: two proofs of one proposition convert, so two
//! holes with one goal are one value and nothing compares their
//! evidence. Its site applies it to the values of the locals and of the
//! hypotheses, which the rule of a call checks at the binders, so an
//! argument beside the binders is refused there.
//!
//! Time: the goal, the reading and the check of the certificate. Space:
//! the problem read.

use luminus_conversion::for_rules::ConvertingForRules;
use luminus_count::for_rules::CountingForRules;
use luminus_terms::arithmetic::Certificate;
use luminus_work::for_rules::WorkForRules;

use crate::asked::Asked;
use crate::layer::Typing;
use crate::parts::{PartAt, PartStep, Parts};
use crate::typed::Typed;
use crate::value::Value;
use luminus_conversion::judgment::{Fact, FactRead, JudgedFacts, Judgment, Premises};
use luminus_work::builder::Fresh;
use luminus_work::certificate::refutes;
use luminus_work::run::{Refusal, Wrong};

/// The binders of a closed goal opened: the types of its hypotheses, and
/// what it proves.
struct Closed {
    hypotheses: Vec<Value>,
    proved: Value,
}

impl<'s> Typing<'s> {
    /// The rule of a decided hole: its one part is the goal, a function
    /// type whose first `locals` binders are locals and whose others are
    /// the hypotheses, typed where no local is visible and nothing runs
    /// (`Decided`, `parts.rs`).
    pub(crate) fn decided(
        &mut self,
        node: Fresh,
        locals: u32,
        certificate: Vec<u32>,
    ) -> PartStep<Decided> {
        self.enter_erased();
        let rule = Decided {
            node,
            locals,
            certificate,
        };
        PartStep::asks(self, Box::new(rule), PartAt::Any)
    }

    /// What the evidence of a decided term reads, checked: its goal
    /// `goal`, closed, its binders opened, the hypotheses read as facts and
    /// refuted by `certificate` with what is proved, or a judgment read off
    /// the type with them as the facts, every hypothesis read. A writer
    /// that writes a decided term into another block reads it there too
    /// (`writer/quote.rs`), so the block states the rules and the
    /// instances the reading reads, as every reading of its check does.
    ///
    /// # Errors
    ///
    /// As `decided`.
    pub(crate) fn decided_reads(
        &mut self,
        goal: Value,
        locals: u32,
        certificate: &[u32],
    ) -> Result<(), Refusal> {
        let Closed {
            hypotheses: types,
            proved,
        } = self.closed_binders(goal, locals)?;
        let read = match self.judgment_goal(proved)? {
            Some((judgment, part)) => {
                if !certificate.is_empty() {
                    return Err(Wrong::NotRefuted.into());
                }
                self.judged(judgment, part, &types)?
                    .ok_or(Wrong::NotRefuted)?
            }
            None => {
                let reading = self.read_hole(&types, proved)?.ok_or(Wrong::NotRefuted)?;
                if luminus_work::run::tracing() {
                    eprintln!(
                        "recheck trace: decided problem {:?} certificate {:?}",
                        reading.problem,
                        Certificate::from_words(certificate)
                    );
                }
                let read = Certificate::from_words(certificate)
                    .and_then(|read| refutes(&reading.problem, &read).ok())
                    .ok_or(Wrong::NotRefuted)?;
                reading.named(&read)
            }
        };
        // Every hypothesis is one the evidence read.
        let mut asked = Asked::new(types.len());
        for place in read {
            asked.ask(place)?;
        }
        Ok(asked.whole()?)
    }

    /// The binders of a closed goal opened, each a new variable: the types
    /// of those past the first `locals`, the hypotheses, and the result.
    fn closed_binders(&mut self, goal: Value, locals: u32) -> Result<Closed, Wrong> {
        let Value::FunctionType(closure) =
            self.evaluating(|machine, work| machine.force(work, goal))?
        else {
            return Err(Wrong::malformed());
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() < locals {
            return Err(Wrong::malformed());
        }
        let mut types = Vec::with_capacity((telescope.count() - locals) as usize);
        for place in 0..telescope.count() {
            let type_ = self.parameter(&telescope)?;
            if place >= locals {
                types.push(type_);
            }
            self.bind(&mut telescope)?;
        }
        Ok(Closed {
            hypotheses: types,
            proved: self.result(&telescope)?,
        })
    }

    /// The places of the facts `part` has the property `judgment` by,
    /// with the types of the hypotheses as the facts: none where it has it
    /// by none. At each part the walk asks, the first fact that answers is
    /// read: a fact `J(X)` answers at a part that converts with `X`, and a
    /// fact of a premise that is no judgment where the premise converts
    /// with its type. A fact that answers where another already did is
    /// read by nothing.
    fn judged(
        &mut self,
        judgment: Judgment,
        part: Value,
        types: &[Value],
    ) -> Result<Option<Vec<usize>>, Refusal> {
        let given: Vec<Fact> = types
            .iter()
            .map(|&type_| Fact { type_, over: false })
            .collect();
        let mut read = Vec::new();
        let holds = self
            .judge_type(
                judgment,
                part,
                &mut JudgedFacts::Given(&given),
                Premises::Fail,
                &mut read,
            )?
            .is_none();
        let mut places = vec![false; types.len()];
        for read in read {
            if let FactRead::Fact { place, .. } = read {
                places[place] = true;
            }
        }
        let places = (0..types.len()).filter(|&place| places[place]).collect();
        Ok(holds.then_some(places))
    }
}

/// The rule of a decided hole in work: it asks the goal.
pub struct Decided {
    node: Fresh,
    locals: u32,
    certificate: Vec<u32>,
}

/// The one part the rule of a decided hole asks: its goal.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Goal;

impl crate::waiting::sealed::Sealed for Decided {}

impl Parts for Decided {
    type Part = Goal;
    type Read = ();

    fn asked(&self) -> Goal {
        Goal
    }

    fn reads<'s>(&self, _check: &mut Typing<'s>, _part: &Typed) -> Result<(), Refusal> {
        Ok(())
    }

    /// # Errors
    ///
    /// `NotAType` where the goal is none, `Malformed` where it is no
    /// function type of at least `locals` binders, `NotRefuted` where the
    /// proved is no goal form, where a hypothesis reads as no fact, or
    /// where the certificate does not refute what the hypotheses and the
    /// proved read, or holds a step it does not read, and `Unread` where
    /// a hypothesis is read by no step.
    fn taken<'s>(
        self: Box<Self>,
        check: &mut Typing<'s>,
        goal: Typed,
        (): (),
    ) -> Result<PartStep<Self>, Refusal> {
        let Self {
            node,
            locals,
            certificate,
        } = *self;
        check.take(&goal)?;
        check.is_sort(goal.type_())?;
        check.leave();
        let goal_value = check.value(&goal)?;
        check.decided_reads(goal_value, locals, &certificate)?;
        let goal_term = check.here(&goal);
        Ok(PartStep::Typed(check.typed(
            node,
            goal_value,
            None,
            |builder| builder.decided(goal_term, locals, &certificate).term(),
        )))
    }
}
