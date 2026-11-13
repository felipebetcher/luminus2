//! The rule of a hole the checker decided (`language/proofs.md`,
//! Proofs, The `decided` term): its goal is a type, each hypothesis is
//! typed, and the certificate refutes what the goal and the types of the
//! hypotheses read (`reading.rs`, `certificate.rs`). The term is a proof
//! of its goal; its parts stand where nothing runs.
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
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::typed::{Over, Typed};

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The rule of a decided hole: `goal` gives the goal, a type, and
    /// `hypothesis` each of `count` hypotheses, all where nothing runs.
    ///
    /// # Errors
    ///
    /// `NotAType` where the goal is none, and `NotRefuted` where the goal
    /// is no goal form or the certificate does not refute what it and
    /// the hypotheses read.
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
        let reading = self
            .read_hole(&types, goal_value)
            .map_err(Refusal::from)?
            .ok_or(Refusal::from(Wrong::NotRefuted))?;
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
}
