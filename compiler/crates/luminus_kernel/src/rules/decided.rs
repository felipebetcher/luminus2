//! The rule of a hole the checker decided (`language/proofs.md`,
//! Proofs, The `decided` term): its goal is a type, each hypothesis is
//! checked at the type the term states for it, which is read as a fact,
//! and the certificate refutes what the goal and those types read
//! (`reading.rs`, `certificate.rs`). The type is stated, as a branch
//! states the types of its hypotheses: a substitution may make a
//! hypothesis a function or a tuple, which has no type of its own.
//! The rule reads the stated types, then the evidence, then asks its
//! driver for the hypotheses the evidence read, each at its type, and no
//! other (`asked.rs`): those whose statements a step of the certificate
//! names (`certificate.rs`, `Read`; `Reading::named`), or the facts that
//! first answer a part of a judgment's walk. So a term names what its
//! evidence reads, and one that holds a hypothesis more is refused where
//! its driver ends (`Unread`). A goal of a judgment read off a type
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
//! goal: the type of each hypothesis, the evidence against them, then
//! each hypothesis it read.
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

use crate::rules::certificate::refutes;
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
    /// hypothesis the evidence read refuses at its type, and `NotRefuted`
    /// where the goal is no goal form, where a hypothesis reads as no
    /// fact, or where the certificate does not refute what the goal and
    /// the hypotheses read, or holds a step it does not read.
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
        let stated_parts = (|| {
            let goal = goal(self)?;
            self.take(&goal).map_err(Refusal::from)?;
            self.is_sort(goal.type_())?;
            let mut written = Vec::with_capacity(count);
            let mut types = Vec::with_capacity(count);
            for place in 0..count {
                let type_ = stated(self, place)?;
                self.take(&type_).map_err(Refusal::from)?;
                self.is_sort(type_.type_())?;
                types.push(self.value(&type_).map_err(Refusal::from)?);
                written.push(type_);
            }
            Ok::<_, E>((goal, written, types))
        })();
        self.leave();
        let (goal, written, types) = stated_parts?;
        let goal_value = self.value(&goal).map_err(Refusal::from)?;
        let read = match self.judgment_goal(goal_value).map_err(Refusal::from)? {
            Some((judgment, part)) => {
                if !certificate.is_empty() {
                    return Err(Refusal::from(Wrong::NotRefuted).into());
                }
                self.judged(judgment, part, &types)?
                    .ok_or(Refusal::from(Wrong::NotRefuted))?
            }
            None => {
                let reading = self
                    .read_hole(&types, goal_value)
                    .map_err(Refusal::from)?
                    .ok_or(Refusal::from(Wrong::NotRefuted))?;
                let read = Certificate::from_words(certificate)
                    .and_then(|read| refutes(&reading.problem, &read).ok())
                    .ok_or(Refusal::from(Wrong::NotRefuted))?;
                reading.named(&read)
            }
        };
        // The hypotheses the evidence read, each checked at the type
        // stated for it: a hypothesis it did not read is never asked for.
        self.enter_erased();
        let checked = (|| {
            let mut hypotheses = Vec::with_capacity(read.len());
            for &place in &read {
                let asked = self.expected(types[place]);
                let part = hypothesis(self, place, asked)?;
                self.part_at::<E>(&part, asked)?;
                hypotheses.push(part);
            }
            Ok::<_, E>(hypotheses)
        })();
        self.leave();
        let hypotheses = checked?;
        let goal_term = self.here(&goal);
        let terms: Vec<Term> = hypotheses.iter().map(|part| self.here(part)).collect();
        let type_terms: Vec<Term> = read
            .iter()
            .map(|&place| self.here(&written[place]))
            .collect();
        Ok(self.typed(node, goal_value, None, |builder| {
            builder.decided(goal_term, &terms, &type_terms, certificate)
        }))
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
