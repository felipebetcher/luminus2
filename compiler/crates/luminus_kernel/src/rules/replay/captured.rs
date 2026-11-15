//! What no lambda captures (`language/syntax.md`, What no lambda
//! captures): a local bound outside a lambda and mentioned inside it, in
//! no type position, is held at `ghost` there, so its type is judged by
//! `Capturable` (`judgment.rs`): a fact of one thread, an `In`, refuses
//! it, LUS4028 (`CaptureOfFactNotObjective`). An erased lambda whose
//! result is objective under its binders captures anything: what it gives
//! holds at every view, whatever its captures hold at.
//!
//! The count keeps each capture as the rule of a variable meets it, erased
//! or not (`Check::captured`), since a fact is mentioned in erased
//! positions, where the log keeps no use; they are judged here, once the
//! member is whole and its unknowns are solved, each under the refinement
//! in force where it was met (`Check::refine_to`). A part the walk leaves
//! open, a variable, an application of one, a call that does not reduce,
//! is answered by a fact `Capturable` or `Objective` of the environment
//! the capture stands in: its locals whose type is one, read once for
//! each capture that meets such a part.
//!
//! Time: for each capture, one walk of its type, and where a part is
//! open, the locals of its environment once and one comparison for each
//! fact at each such part. Space: those facts.

use luminus_terms::Kind;

use crate::rules::check::Check;
use crate::rules::count::{Capture, FaultKind};
use crate::rules::judgment::{FactAsked, Judgment};
use crate::rules::run::{Refusal, Run};
use crate::rules::value::{Environment, Value};

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Judges what the lambdas of the member captured, each a fault where
    /// its type is not capturable.
    pub(super) fn judge_captures(
        &mut self,
        captures: Vec<Capture<R::Unknown, R::Place>>,
    ) -> Rule<'s, (), R> {
        let around = self.refinement();
        let judged = self.judge_each(captures);
        self.refine_to(around);
        judged
    }

    fn judge_each(&mut self, captures: Vec<Capture<R::Unknown, R::Place>>) -> Rule<'s, (), R> {
        for capture in captures {
            // Under the refinement it was met under: a branch's variables
            // read as their constructors there.
            self.refine_to(capture.refinement);
            let mut facts = None;
            // A capture is judged by the facts `Capturable` and `Objective`
            // of its environment; a premise of an instance that is no
            // judgment has none there.
            let mut answer = |check: &mut Self, asked: FactAsked<R::Unknown>| match asked {
                FactAsked::Part(_, part) => {
                    check.fact_in_scope(capture.environment, &mut facts, part)
                }
                FactAsked::Premise(_) => Ok(false),
            };
            if self.kind_value(capture.kind)? == Kind::Erased
                && let Some(result) = capture.result
                && self
                    .judge_type(Judgment::Objective, result, &mut answer)?
                    .is_none()
            {
                continue;
            }
            let type_ = self.state.region.locals[capture.local.0].type_;
            if self
                .judge_type(Judgment::Capturable, type_, &mut answer)?
                .is_some()
            {
                self.count.place = capture.place;
                self.fault(
                    FaultKind::CaptureOfFactNotObjective,
                    Some(capture.local),
                    None,
                );
            }
        }
        Ok(())
    }

    /// Whether a fact `Capturable` or `Objective` of the locals of
    /// `environment` holds at a part the walk leaves open; the facts are
    /// read the first time one is asked.
    fn fact_in_scope(
        &mut self,
        environment: Environment,
        facts: &mut Option<Vec<Value<R::Unknown>>>,
        part: Value<R::Unknown>,
    ) -> Rule<'s, bool, R> {
        if !matches!(self.weak_head(part)?, Value::Local(_) | Value::Neutral(_)) {
            return Ok(false);
        }
        if facts.is_none() {
            *facts = Some(self.facts_of(environment)?);
        }
        for &fact in facts.iter().flatten() {
            if self.same_type(fact, part)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The types a fact `Capturable` or `Objective` among the locals of an
    /// environment is of. O(the locals of the environment).
    fn facts_of(&mut self, mut environment: Environment) -> Rule<'s, Vec<Value<R::Unknown>>, R> {
        let mut facts = Vec::new();
        while let Some(frame) = environment.frame {
            let node = self.state.region.frames[frame.0];
            for position in node.start..node.start + environment.visible {
                let Some(Value::Local(local)) = self.state.region.value(position) else {
                    continue;
                };
                let type_ = self.state.region.locals[local.0].type_;
                if let Some((judgment, of)) = self.judgment_goal(type_)?
                    && Judgment::Capturable.answered_by(judgment)
                {
                    facts.push(of);
                }
            }
            environment = node.parent;
        }
        Ok(facts)
    }

    /// Whether two types convert, with nothing kept of the comparison.
    fn same_type(&mut self, one: Value<R::Unknown>, other: Value<R::Unknown>) -> Rule<'s, bool, R> {
        match self.convert(one, other) {
            Ok(crate::rules::run::Conversion::Equal) => Ok(true),
            Ok(_) => Ok(false),
            Err(wrong) => Err(Refusal::Wrong(wrong)),
        }
    }
}
