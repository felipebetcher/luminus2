//! The rule of a hole the checker decided (`language/proofs.md`,
//! Proofs, The `decided` term): its goal is a type, each hypothesis is
//! checked at the type the term states for it, which is read as a fact,
//! and the certificate refutes what the goal and those types read
//! (`reading.rs`, `certificate.rs`). The type is stated, as a branch
//! states the types of its hypotheses: a substitution may make a
//! hypothesis a function or a tuple, which has no type of its own.
//! A proof reads every hypothesis it names: one that no step of the
//! certificate names is refused (`Reading::named`), as is one read into
//! the problem only, so a term names what its evidence reads and nothing
//! else stands in its list. A goal of a judgment read off a type
//! (`Objective`, `Splits`, `Capturable`, `NoSize`, `Plain`, `NoMask`) has
//! no certificate: the type is read again with the types of the
//! hypotheses as the facts (`judgment.rs`), each an instance `J(X)` that
//! holds at a part converting with `X` or the fact of a premise, and each
//! must hold where the walk asks. The term is a proof of its goal; its
//! parts stand where nothing runs.
//!
//! The evidence is a certificate, a reading of a type, or a term typed
//! against the goal, as the proof of an equality is
//! (`writer/proof.rs`). The rule checks it once, over the binders of its
//! goal: the type of each hypothesis, then the evidence against them.
//! The term is closed over the locals it reads, so it proves its goal
//! wherever it is applied, to the locals of its site or to what a
//! substitution made of them.
//!
//! As a value it is a new variable of its goal, a proof nothing opens:
//! two proofs of one proposition convert, so two holes with one goal are
//! one value and nothing compares their evidence.
//!
//! Time: the parts, the reading and the check of the certificate. Space:
//! the problem read.

use luminus_terms::Term;
use luminus_terms::arithmetic::Certificate;

use crate::rules::check::Check;
use crate::rules::judgment::{FactAsked, Judgment};
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::typed::{Expected, Over, Typed};
use crate::rules::value::Value;

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The rule of a decided hole: `goal` gives the goal, a type,
    /// `stated` the type of each of `count` hypotheses, and `hypothesis`
    /// each hypothesis at its type, all where nothing runs.
    ///
    /// # Errors
    ///
    /// `NotAType` where the goal or a stated type is none, what a
    /// hypothesis refuses at its type, and `NotRefuted` where the goal is
    /// no goal form, where a hypothesis reads as no fact, or where the
    /// certificate does not refute what the goal and the hypotheses read.
    pub fn decided<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        goal: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E> + Send,
        count: usize,
        mut stated: impl FnMut(&mut Self, usize) -> Result<Typed<R::Unknown>, E> + Send,
        mut hypothesis: impl FnMut(
            &mut Self,
            usize,
            Expected<R::Unknown>,
        ) -> Result<Typed<R::Unknown>, E>
        + Send,
        certificate: &[u32],
    ) -> Result<Typed<R::Unknown>, E> {
        self.enter_erased();
        let parts = (|| {
            let goal = goal(self)?;
            self.take(&goal).map_err(Refusal::from)?;
            self.is_sort(goal.type_())?;
            let mut hypotheses = Vec::with_capacity(count);
            let mut types = Vec::with_capacity(count);
            let mut stated_types = Vec::with_capacity(count);
            for place in 0..count {
                let type_ = stated(self, place)?;
                self.take(&type_).map_err(Refusal::from)?;
                self.is_sort(type_.type_())?;
                let stated = self.value(&type_).map_err(Refusal::from)?;
                let asked = self.expected(stated);
                let part = hypothesis(self, place, asked)?;
                self.part_at::<E>(&part, asked)?;
                stated_types.push(asked.type_());
                types.push(type_);
                hypotheses.push(part);
            }
            Ok::<_, E>((goal, hypotheses, types, stated_types))
        })();
        self.leave();
        let (goal, hypotheses, written_types, types) = parts?;
        let goal_value = self.value(&goal).map_err(Refusal::from)?;
        if let Some((judgment, part)) = self.judgment_goal(goal_value).map_err(Refusal::from)? {
            if !certificate.is_empty() || !self.judged(judgment, part, &types)? {
                return Err(Refusal::from(Wrong::NotRefuted).into());
            }
            let (goal_term, terms, type_terms) =
                self.decided_parts(&goal, &hypotheses, &written_types);
            return Ok(self.typed(node, goal_value, None, |builder| {
                builder.decided(goal_term, &terms, &type_terms, certificate)
            }));
        }
        let reading = self
            .read_hole(&types, goal_value)
            .map_err(Refusal::from)?
            .ok_or(Refusal::from(Wrong::NotRefuted))?;
        // A hypothesis the term names is one a step of the certificate
        // reads: one read into the problem and named by no step is no
        // part of the proof.
        let Some(read) = Certificate::from_words(certificate) else {
            return Err(Refusal::from(Wrong::NotRefuted).into());
        };
        let named = reading.named(&read);
        if named.len() != hypotheses.len()
            || crate::rules::certificate::refutes(&reading.problem, &read).is_err()
        {
            return Err(Refusal::from(Wrong::NotRefuted).into());
        }
        let (goal_term, terms, type_terms) = self.decided_parts(&goal, &hypotheses, &written_types);
        Ok(self.typed(node, goal_value, None, |builder| {
            builder.decided(goal_term, &terms, &type_terms, certificate)
        }))
    }

    /// The terms of a decided hole's parts where it stands.
    fn decided_parts(
        &mut self,
        goal: &Typed<R::Unknown>,
        hypotheses: &[Typed<R::Unknown>],
        types: &[Typed<R::Unknown>],
    ) -> (Term, Vec<Term>, Vec<Term>) {
        let goal = self.here(goal);
        let hypotheses = hypotheses.iter().map(|part| self.here(part)).collect();
        let types = types.iter().map(|part| self.here(part)).collect();
        (goal, hypotheses, types)
    }

    /// Whether `part` has the property `judgment` with the types of the
    /// hypotheses as the facts, and each is read: a fact `J(X)` holds at a
    /// part that converts with `X` and that the walk asks, and a fact of a
    /// premise that is no judgment where the premise converts with its
    /// type. Every fact that holds where the walk asks is read, so a
    /// hypothesis nothing reads is one the term need not name.
    fn judged(
        &mut self,
        judgment: Judgment,
        part: Value<R::Unknown>,
        types: &[Value<R::Unknown>],
    ) -> Result<bool, Refusal<R::Unknown>> {
        let mut read = vec![false; types.len()];
        let mut facts = |check: &mut Self, asked: FactAsked<R::Unknown>| {
            let mut holds = false;
            for (place, &type_) in types.iter().enumerate() {
                let answers = match asked {
                    FactAsked::Part(judgment, part) => match check.judgment_goal(type_)? {
                        Some((fact, of)) => {
                            judgment.answered_by(fact) && check.converts_as_it_stands(of, part)?
                        }
                        None => false,
                    },
                    FactAsked::Premise(premise) => check.converts_as_it_stands(type_, premise)?,
                };
                if answers {
                    read[place] = true;
                    holds = true;
                }
            }
            Ok(holds)
        };
        let holds = self.judge_type(judgment, part, &mut facts)?.is_none();
        Ok(holds && read.iter().all(|&read| read))
    }
}
