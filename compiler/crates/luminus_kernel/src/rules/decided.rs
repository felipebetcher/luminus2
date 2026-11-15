//! The rule of a hole the checker decided (`language/proofs.md`,
//! Proofs, The `decided` term): its goal is a type, each hypothesis is
//! typed and read as a fact, and the certificate refutes what the goal
//! and the types of the hypotheses read (`reading.rs`, `certificate.rs`).
//! A hypothesis read as nothing is refused: the term names what its
//! certificate may read, and nothing else stands in its list. A goal of a
//! judgment read off a type, `Objective`, `Splits` or `Capturable`, has
//! no certificate: the type is read again with the types of the
//! hypotheses as the facts (`judgment.rs`), each an instance `J(X)` that
//! holds at a part converting with `X`. The term is a proof of its goal;
//! its parts stand where nothing runs.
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
use crate::rules::judgment::Judgment;
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::typed::{Over, Typed};
use crate::rules::value::Value;

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The rule of a decided hole: `goal` gives the goal, a type, and
    /// `hypothesis` each of `count` hypotheses, all where nothing runs.
    ///
    /// # Errors
    ///
    /// `NotAType` where the goal is none, and `NotRefuted` where the goal
    /// is no goal form, where a hypothesis reads as no fact, or where the
    /// certificate does not refute what the goal and the hypotheses read.
    pub fn decided<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        goal: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E> + Send,
        count: usize,
        mut hypothesis: impl FnMut(&mut Self, usize) -> Result<Typed<R::Unknown>, E> + Send,
        certificate: &[u32],
    ) -> Result<Typed<R::Unknown>, E> {
        self.enter_erased();
        let parts = (|| {
            let goal = goal(self)?;
            self.take(&goal).map_err(Refusal::from)?;
            self.is_sort(goal.type_())?;
            let mut hypotheses = Vec::with_capacity(count);
            for place in 0..count {
                let part = hypothesis(self, place)?;
                self.take(&part).map_err(Refusal::from)?;
                hypotheses.push(part);
            }
            Ok::<_, E>((goal, hypotheses))
        })();
        self.leave();
        let (goal, hypotheses) = parts?;
        let goal_value = self.value(&goal).map_err(Refusal::from)?;
        let types: Vec<_> = hypotheses.iter().map(Typed::type_).collect();
        if let Some((judgment, part)) = self.judgment_goal(goal_value).map_err(Refusal::from)? {
            if !certificate.is_empty() || !self.judged(judgment, part, &types)? {
                return Err(Refusal::from(Wrong::NotRefuted).into());
            }
            let goal_term = self.here(&goal);
            let terms: Vec<Term> = hypotheses.iter().map(|part| self.here(part)).collect();
            return Ok(self.typed(node, goal_value, None, |builder| {
                builder.decided(goal_term, &terms, certificate)
            }));
        }
        let reading = self
            .read_hole(&types, goal_value)
            .map_err(Refusal::from)?
            .ok_or(Refusal::from(Wrong::NotRefuted))?;
        // A hypothesis names a fact the certificate may read: one the
        // reading reads nothing of has no place in the term.
        let read = |place: usize| {
            let source = crate::rules::reading::Source::Hypothesis(place);
            reading.facts.contains(&source)
                || reading.differences.contains(&source)
                || reading.guarded.contains(&source)
        };
        if !(0..hypotheses.len()).all(read) {
            return Err(Refusal::from(Wrong::NotRefuted).into());
        }
        let refuted = Certificate::from_words(certificate).is_some_and(|read| {
            crate::rules::certificate::refutes(&reading.problem, &read).is_ok()
        });
        if !refuted {
            return Err(Refusal::from(Wrong::NotRefuted).into());
        }
        let goal_term = self.here(&goal);
        let terms: Vec<Term> = hypotheses.iter().map(|part| self.here(part)).collect();
        Ok(self.typed(node, goal_value, None, |builder| {
            builder.decided(goal_term, &terms, certificate)
        }))
    }

    /// Whether `part` has the property `judgment` with the types of the
    /// hypotheses as the facts: a fact `J(X)` holds at a part that
    /// converts with `X`.
    fn judged(
        &mut self,
        judgment: Judgment,
        part: Value<R::Unknown>,
        types: &[Value<R::Unknown>],
    ) -> Result<bool, Refusal<R::Unknown>> {
        let mut facts = |check: &mut Self, asked: Value<R::Unknown>| {
            for &type_ in types {
                let Some((fact, of)) = check.judgment_goal(type_)? else {
                    continue;
                };
                if judgment.answered_by(fact) && check.converts_as_it_stands(of, asked)? {
                    return Ok(true);
                }
            }
            Ok(false)
        };
        Ok(self.judge_type(judgment, part, &mut facts)?.is_none())
    }
}
