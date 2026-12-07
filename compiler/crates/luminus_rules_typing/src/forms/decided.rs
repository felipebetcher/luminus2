//! The rule of a hole the checker decided (`language/proofs.md`,
//! Proofs, The `decided` term). The term is closed: its goal is a function
//! type that reads nothing of the scope, typed where no local is visible,
//! whose first binders are the locals the proof reads and whose others are
//! its hypotheses, each at the type the reading read it at; its result is
//! what is proved. The goal is the rule's one part (`parts.rs`). The rule
//! opens the goal's binders, each a new variable,
//! reads the type of each hypothesis as a fact, and the certificate
//! refutes what those types and the result read (`reader.rs`,
//! `certificate.rs`). Every hypothesis must be read: those whose
//! statements a step of the certificate names (`certificate.rs`, `Read`;
//! `Reading::named`), or the facts that first answer a part of a
//! judgment's walk, and a hypothesis no step reads is refused (`Unread`,
//! `asked.rs`). A goal of a judgment read off a type (`Objective`,
//! `Splits`, `Capturable`, `NoSize`, `Plain`, `NoMask`) has no
//! certificate: the type is read again with the types of the hypotheses
//! as the facts (`judgment.rs`), each an instance `J(X)` that holds at a
//! part converting with `X`, a fact over parameters, or the fact of a
//! premise, and each must hold where the walk asks. The term stands where nothing runs.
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

use crate::kernel::typed::TypedPartsForRules;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_use_count::layer::HoldsCountKept;
use luminus_terms::arithmetic::Certificate;

use crate::kernel::asked::Asked;
use crate::kernel::layer::Typing;
use crate::kernel::steps::parts::{PartAt, PartStep, Parts};
use crate::kernel::typed::Typed;
use crate::value::Environment;
use crate::value::Value;
use luminus_rules_block_in_work::builder::Fresh;
use luminus_rules_block_in_work::certificate::refutes;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::arithmetic::reader::Reading;
use luminus_rules_conversion::judgment::{FactRead, JudgedFacts, Judgment, Premises};
use luminus_terms::Term;

/// The binders of a closed goal opened: the types of its hypotheses, and
/// what it proves.
struct Closed {
    hypotheses: Vec<Value>,
    proved: Value,
}

/// A closed goal read (`Typing::closed_read`): a judgment at a part, with
/// the types of the hypotheses, or a goal of arithmetic, its reading
/// (none where it reads none) and how many hypotheses it has.
enum ClosedRead {
    Judged {
        judgment: Judgment,
        part: Value,
        hypotheses: Vec<Value>,
    },
    Arithmetic {
        reading: Option<Box<Reading>>,
        hypotheses: usize,
    },
}

impl<'s> Typing<'_, 's> {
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
        self.count_kept_mut().enter_erased();
        let rule = Decided {
            node,
            locals,
            certificate,
        };
        PartStep::asks(self, Box::new(rule), PartAt::Any)
    }

    /// What the evidence of a decided term reads, checked: its goal
    /// `goal`, closed, read (`closed_read`), and the hypotheses refuted by
    /// `certificate` with what is proved, or a judgment read off the type
    /// with them as the facts, every hypothesis read. A writer that writes
    /// a decided term into another block reads it there too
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
        let (read, hypotheses) = match self.closed_read(goal, locals)? {
            ClosedRead::Judged {
                judgment,
                part,
                hypotheses,
            } => {
                if !certificate.is_empty() {
                    return Err(Wrong::NotRefuted.into());
                }
                let read = self
                    .judged(judgment, part, &hypotheses)?
                    .ok_or(Wrong::NotRefuted)?;
                (read, hypotheses.len())
            }
            ClosedRead::Arithmetic {
                reading,
                hypotheses,
            } => {
                let reading = reading.ok_or(Wrong::NotRefuted)?;
                let read = Certificate::from_words(certificate)
                    .and_then(|read| refutes(&reading.problem, &read).ok())
                    .ok_or(Wrong::NotRefuted)?;
                (reading.named(&read), hypotheses)
            }
        };
        // Every hypothesis is one the evidence read.
        let mut asked = Asked::new(hypotheses);
        for place in read {
            asked.ask(place)?;
        }
        Ok(asked.whole()?)
    }

    /// The problem of arithmetic a closed goal is read as, the one reading
    /// of a decided hole: what the rule checks a certificate against, and
    /// what the checker searches, so a certificate is found for the
    /// problem it is checked against. None where what the goal proves is
    /// a judgment read off a type, no goal form, or meets an unknown.
    ///
    /// # Errors
    ///
    /// As `decided`, where the goal is no function type of at least
    /// `locals` binders.
    pub fn decided_reading(
        &mut self,
        goal: Value,
        locals: u32,
    ) -> Result<Option<Reading>, Refusal> {
        Ok(match self.closed_read(goal, locals)? {
            ClosedRead::Arithmetic { reading, .. } => reading.map(|reading| *reading),
            ClosedRead::Judged { .. } => None,
        })
    }

    /// A closed goal read: its binders opened, and what it proves either a
    /// judgment with the types of the hypotheses as its facts, or a goal
    /// of arithmetic read with them (`read_hole`).
    fn closed_read(&mut self, goal: Value, locals: u32) -> Result<ClosedRead, Refusal> {
        let Closed { hypotheses, proved } = self.closed_binders(goal, locals)?;
        Ok(match self.converting().judgment_goal(proved)? {
            Some((judgment, part)) => ClosedRead::Judged {
                judgment,
                part,
                hypotheses,
            },
            None => ClosedRead::Arithmetic {
                reading: self
                    .converting()
                    .read_hole(&hypotheses, proved)?
                    .map(Box::new),
                hypotheses: hypotheses.len(),
            },
        })
    }

    /// The goal of a decided term, typed where nothing runs, taken: a
    /// type.
    fn goal_typed(&mut self, goal: &Typed) -> Result<(), Refusal> {
        self.take(goal)?;
        self.is_sort(goal.type_())?;
        Ok(())
    }

    /// The binders of a closed goal opened, each a new variable: the types
    /// of those past the first `locals`, the hypotheses, and the result.
    fn closed_binders(&mut self, goal: Value, locals: u32) -> Result<Closed, Refusal> {
        let Some(closure) = self.converting().settled_head(goal)?.function_type() else {
            return Err(Wrong::malformed().into());
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        if telescope.count() < locals {
            return Err(Wrong::malformed().into());
        }
        let mut types = Vec::with_capacity((telescope.count() - locals) as usize);
        for place in 0..telescope.count() {
            let type_ = self.converting().parameter(&telescope)?;
            if place >= locals {
                types.push(type_);
            }
            self.converting().bind(&mut telescope)?;
        }
        Ok(Closed {
            hypotheses: types,
            proved: self.converting().result(&telescope)?,
        })
    }

    /// The places of the facts `part` has the property `judgment` by,
    /// with the types of the hypotheses as the facts: none where it has it
    /// by none. At each part the walk asks, the first fact that answers is
    /// read: a fact `J(X)` answers at a part that converts with `X`, a
    /// fact over parameters at a part its binders are found for, and a
    /// fact of a premise that is no judgment where the premise converts
    /// with its type. A fact that answers where another already did is
    /// read by nothing.
    fn judged(
        &mut self,
        judgment: Judgment,
        part: Value,
        types: &[Value],
    ) -> Result<Option<Vec<usize>>, Refusal> {
        let mut read = Vec::new();
        let holds = self
            .converting()
            .judge_type(
                judgment,
                part,
                &mut JudgedFacts::Given(types),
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
        // What the walk is trusted to prove, computed where it can be.
        if holds {
            self.converting().definition_agrees(judgment, part)?;
        }
        let places = (0..types.len()).filter(|&place| places[place]).collect();
        Ok(holds.then_some(places))
    }
}

/// The rule of a decided hole in work: it asks the goal.
pub(crate) struct Decided {
    node: Fresh,
    locals: u32,
    certificate: Vec<u32>,
}

/// The one part the rule of a decided hole asks: its goal.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Goal;

impl crate::kernel::steps::waiting::sealed::Sealed for Decided {}

impl Parts for Decided {
    type Part = Goal;
    type Read = ();

    fn asked(&self) -> Goal {
        Goal
    }

    fn reads<'s>(&self, _check: &mut Typing<'_, 's>, _part: &Typed) -> Result<(), Refusal> {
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
    // tidy(decides builder_decided): the rule, which read it
    fn taken<'s>(
        self: Box<Self>,
        check: &mut Typing<'_, 's>,
        goal: Typed,
        (): (),
    ) -> Result<PartStep<Self>, Refusal> {
        let Self {
            node,
            locals,
            certificate,
        } = *self;
        check.goal_typed(&goal)?;
        check.count_kept_mut().leave();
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

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait DecidedForRules<'s> {
    /// The value of the goal of a decided term, `term`, typed as the rule
    /// types it: where no local is visible and nothing runs, a type. The
    /// checker writes a goal so before it searches it, and the rule's part
    /// is taken so (`Decided::taken`).
    ///
    /// # Errors
    ///
    /// What the rules refuse of the term, and `NotAType` where it is none.
    fn decided_goal(&mut self, term: Term) -> Result<Value, Refusal>;
}

impl<'s> DecidedForRules<'s> for Typing<'_, 's> {
    fn decided_goal(&mut self, term: Term) -> Result<Value, Refusal> {
        self.count_kept_mut().enter_erased();
        let typed = self
            .infer_written(term, Environment::EMPTY)
            .and_then(|goal| self.goal_typed(&goal).map(|()| goal));
        self.count_kept_mut().leave();
        Ok(self.value(&typed?)?)
    }
}
