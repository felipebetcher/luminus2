//! What no lambda captures (`language/syntax.md`, What no lambda
//! captures): a local bound outside a lambda and mentioned inside it, in
//! no type position, is held at `ghost` there. A capture is a path: where
//! a field is read of a path written that starts at the local, at any
//! depth, the captures the walk of that path noted are of that field
//! (`capture_narrowed`), and no other. Its type is judged by
//! `Capturable` (`judgment.rs`): a fact of one thread, an `In`, refuses
//! it, LUS4028 (`CaptureOfFactNotObjective`). An erased lambda whose
//! result is objective under its binders captures anything: what it gives
//! holds at every view, whatever its captures hold at.
//!
//! The count keeps each capture as the rule of a variable meets it, erased
//! or not (`Check::captured`), since a fact is mentioned in erased
//! positions, where the log keeps no use, and in what the checker solved
//! inside a lambda, read where its hole stood (`luminus_rules_typing`,
//! `entries.rs`, `read_where_it_stood`); they are judged here, once the
//! member is whole and its unknowns are solved, each under the refinement
//! in force where it was met (`Check::refine_to`). A part the walk leaves
//! open, a variable, an application of one, a call that does not reduce,
//! is answered by a fact `Capturable` or `Objective` of the environment
//! the capture stands in: its locals whose type is one, and the fields of
//! its records at any depth whose type is one, as the hypotheses of a
//! hole there are (`language/proofs.md`, `Objective`), read once for each
//! capture that meets such a part. A fact over parameters among them, a
//! function type whose result is one, answers at the part its result
//! matches, as it does in a hole (`judgment.rs`, `fact_answering`).
//!
//! The type of a capture is read off the local's where it is judged, along
//! its path (`captured_type`): the capture keeps the path and no type, so
//! a reading taken back after it noted a capture takes back nothing the
//! capture holds.
//!
//! Time: for each capture, the fields along its path, one walk of its
//! type, and where a part is
//! open, the locals of its environment and the fields of their records
//! once, and one comparison for each fact at each such part. Space: those
//! facts.

use crate::log::LogForRules;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::RefiningForRules;
use luminus_terms::Kind;

use crate::layer::Counting;
use crate::log::Capture;
use crate::value::{Local, Value};
use luminus_rules_block_in_work::run::FaultKind;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::Spot;
use luminus_rules_conversion::judgment::{JudgedFacts, Judgment, Premises};

impl<'s> Counting<'_, 's> {
    /// Judges what the lambdas of the member captured, each a fault where
    /// its type is not capturable.
    /// `blamed` is where the last fault found blames, for one that
    /// follows them and says no place.
    pub(super) fn judge_captures(&mut self, captures: Vec<Capture>, blamed: &mut Spot) -> Rule<()> {
        let each = luminus_rules_conversion::layer::Refined::ByTheWalk;
        luminus_structures::setting::with(self, each, |check| check.judge_each(captures, blamed))
    }

    fn judge_each(&mut self, captures: Vec<Capture>, blamed: &mut Spot) -> Rule<()> {
        for capture in captures {
            // Under the refinement it was met under: a branch's variables
            // read as their constructors there.
            self.converting().refine_to(capture.refinement);
            // A capture is judged by the facts in the scope of its
            // environment, found the first time one is asked.
            let mut facts = JudgedFacts::Among(capture.environment, None);
            let mut read = Vec::new();
            if self.kind_value(capture.kind)? == Kind::Erased
                && let Some(result) = capture.result
                && self
                    .converting()
                    .judge_type(
                        Judgment::Objective,
                        result,
                        &mut facts,
                        Premises::Fail,
                        &mut read,
                    )?
                    .is_none()
            {
                continue;
            }
            let type_ = self.captured_type(capture.local, &capture.path)?;
            if self
                .converting()
                .judge_type(
                    Judgment::Capturable,
                    type_,
                    &mut facts,
                    Premises::Fail,
                    &mut read,
                )?
                .is_some()
            {
                *blamed = capture.place;
                self.count.faults_mut().fault_at(
                    capture.place,
                    FaultKind::CaptureOfFactNotObjective,
                    Some(capture.local),
                    None,
                );
            }
        }
        Ok(())
    }

    /// The type of what a capture took: the local's, or that of the
    /// field its path ends at, each read off the one before it under the
    /// fields before it (`field_type`). O(the fields along the path and
    /// those before each).
    fn captured_type(&mut self, local: Local, path: &[u32]) -> Rule<Value> {
        let mut value = Value::local(local);
        let mut type_ = self.machine.region()[local].type_();
        for &field in path {
            let (_, field_type) = self.field_type(type_, value, field)?;
            value = self.machine.project(self.writer, value, field)?;
            type_ = field_type;
        }
        Ok(type_)
    }
}
