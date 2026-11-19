//! The rule of a hole the checker decided (`language/proofs.md`,
//! Proofs, The `decided` term). The term is closed: its goal is a function
//! type that reads nothing of the scope, typed where no local is visible,
//! whose first binders are the locals the proof reads and whose others are
//! its hypotheses, each at the type the reading read it at; its result is
//! what is proved. The rule opens the goal's binders, each a new variable,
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

use luminus_terms::arithmetic::Certificate;
use luminus_terms::{Form, Read, Tag, Term};

use crate::rules::asked::Asked;
use crate::rules::check::Check;
use crate::rules::evaluate::Control;
use crate::rules::extension::{Extension, Rule, Table};
use crate::rules::judgment::{FactAsked, Judgment};
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::typed::{Over, Typed};
use crate::rules::value::{Environment, Head, Value};
use luminus_checker::certificate::refutes;

/// The rule of a hole the checker decided.
pub struct Decided;

impl<'s, R: Run<'s>> Extension<'s, R> for Decided {
    // A proof nothing opens.
    const RULES: Table<'s, R> = Table::<'s, R>::of("decided")
        .evaluates(Tag::Decided, "a decided proof", |state, _, closure| {
            let closure = state.region.closure(closure);
            Ok(Control::Return(state.region.neutral(
                Head::Decided(closure),
                None,
                None,
            )))
        })
        .types(
            Tag::Decided,
            "a decided proof",
            |door, term, environment| door.engine().infer_decided(term, environment),
        );
}

/// The binders of a closed goal opened: the types of its hypotheses, and
/// what it proves.
struct Closed<U> {
    hypotheses: Vec<Value<U>>,
    proved: Value<U>,
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The rule of a decided hole: `goal` gives the goal, a function type
    /// whose first `locals` binders are locals and whose others are the
    /// hypotheses, typed where no local is visible and nothing runs.
    ///
    /// # Errors
    ///
    /// `NotAType` where the goal is none, `Malformed` where it is no
    /// function type of at least `locals` binders, `NotRefuted` where the
    /// proved is no goal form, where a hypothesis reads as no fact, or
    /// where the certificate does not refute what the hypotheses and the
    /// proved read, or holds a step it does not read, and `Unread` where
    /// a hypothesis is read by no step.
    pub fn decided<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        goal: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E> + Send,
        locals: u32,
        certificate: &[u32],
    ) -> Result<Typed<R::Unknown>, E> {
        self.enter_erased();
        let stated = (|| {
            let goal = goal(self)?;
            self.take(&goal).map_err(Refusal::from)?;
            self.is_sort(goal.type_())?;
            Ok::<_, E>(goal)
        })();
        self.leave();
        let goal = stated?;
        let goal_value = self.value(&goal).map_err(Refusal::from)?;
        self.decided_reads(goal_value, locals, certificate)?;
        let goal_term = self.here(&goal);
        Ok(self.typed(node, goal_value, None, |builder| {
            builder.decided(goal_term, locals, certificate)
        }))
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
        goal: Value<R::Unknown>,
        locals: u32,
        certificate: &[u32],
    ) -> Result<(), Refusal<R::Unknown>> {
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
    fn closed_binders(
        &mut self,
        goal: Value<R::Unknown>,
        locals: u32,
    ) -> Result<Closed<R::Unknown>, Wrong> {
        let Value::FunctionType(closure) = self.state.force(&self.run, goal)? else {
            return Err(Wrong::Malformed);
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() < locals {
            return Err(Wrong::Malformed);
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
        part: Value<R::Unknown>,
        types: &[Value<R::Unknown>],
    ) -> Result<Option<Vec<usize>>, Refusal<R::Unknown>> {
        let mut read = vec![false; types.len()];
        let mut facts = |check: &mut Self, asked: FactAsked<R::Unknown>| {
            let first = check.first_answering(asked, types)?;
            if let Some(place) = first {
                read[place] = true;
            }
            Ok(first.is_some())
        };
        let holds = self.judge_type(judgment, part, &mut facts)?.is_none();
        let places = (0..types.len()).filter(|&place| read[place]).collect();
        Ok(holds.then_some(places))
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The type of a decided hole of a finished term: its goal is read
    /// where no local is visible, so the term reads nothing of the scope.
    #[inline(never)]
    fn infer_decided(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Decided {
            goal,
            locals,
            certificate,
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        let certificate = certificate.to_vec();
        self.decided(
            Self::read_node(term, environment),
            |check| check.infer(goal, Environment::EMPTY),
            locals,
            &certificate,
        )
    }
}
