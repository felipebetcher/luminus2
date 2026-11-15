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
            // A capture is judged by the facts among the locals of its
            // environment, read the first time one is asked.
            let mut facts = None;
            let mut answer = |check: &mut Self, asked: FactAsked<R::Unknown>| {
                if facts.is_none() {
                    facts = Some(check.facts_of(capture.environment)?);
                }
                let facts = facts.as_deref().unwrap_or_default();
                Ok(check.facts_answering(asked, facts)?.contains(&true))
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

    /// The types of the locals of an environment that are facts, of a
    /// type of class `proposition`, as a judgment of a type is. O(the
    /// locals of the environment).
    fn facts_of(&mut self, mut environment: Environment) -> Rule<'s, Vec<Value<R::Unknown>>, R> {
        let mut facts = Vec::new();
        while let Some(frame) = environment.frame {
            let node = self.state.region.frames[frame.0];
            for position in node.start..node.start + environment.visible {
                let Some(Value::Local(local)) = self.state.region.value(position) else {
                    continue;
                };
                let type_ = self.state.region.locals[local.0].type_;
                if self.judgment_goal(type_)?.is_some()
                    || matches!(self.class_of(type_), Ok(class) if class.proposition)
                {
                    facts.push(type_);
                }
            }
            environment = node.parent;
        }
        Ok(facts)
    }
}
