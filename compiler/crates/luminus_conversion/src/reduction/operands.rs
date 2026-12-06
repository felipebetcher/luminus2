//! Two steps of a rule that compares (`spine.rs`, `compared_step`) that
//! take a value the machine computes again at what they open: a call of a
//! function the rules compute at its operands opened (`operands_step`),
//! and an array that repeats an item a count that was no closed number,
//! at its count computed (`repeated_step`).
//!
//! Time: the operands, or the count's weak head and the array.
//!
//! tidy(as_it_stands): a step of a comparison or of a decider's reading: an unknown it meets is
//! noted (`Region::met`), and the one maker of "apart" or of a refutation answers blocked where its
//! reading met one (`different_after`, `Failure::refuted`)

use crate::layer::Converting;
use crate::reduction::spine::{Spine, Stepped};
use crate::value::{Elimination, Value};
use luminus_work::for_rules::WorkForRules;
use luminus_work::run::Wrong;

impl<'s> Converting<'s> {
    /// A call of a function the rules compute whose operand a rule that
    /// compares opens, as a float that a declared function gives
    /// (`equation.rs`): the call at the bottom of the spine again at the
    /// operands opened, which the machine then computes. None where no
    /// operand opens to a number, a word or a float literal. Time: the
    /// operands.
    pub(crate) fn operands_step(&mut self, spine: &Spine) -> Result<Option<Stepped>, Wrong> {
        let found = spine.nodes().iter().enumerate().find_map(|(at, &node)| {
            Some((
                at,
                node,
                self.evaluating(|machine, work| machine.computed_call(work, node))?,
            ))
        });
        let Some((at, neutral, call)) = found else {
            return Ok(None);
        };
        let given = crate::evaluate::State::arguments_given(&call);
        let mut values = Vec::with_capacity(given as usize);
        let mut opened = false;
        for position in 0..given {
            let mut value = self.state().argument_of(&call, position)?;
            if (call.first()..call.first() + call.operands()).contains(&position) {
                let head = self.weak_head(value)?;
                if head.as_it_stands().neutral().is_none()
                    || self
                        .evaluating(|machine, work| machine.float_bits(work, head))
                        .is_some()
                {
                    opened |=
                        head != self.evaluating(|machine, work| machine.force(work, value))?;
                    value = head;
                }
            }
            values.push(value);
        }
        if !opened {
            return Ok(None);
        }
        let node = self.state().region()[neutral];
        let arguments = self.state_mut().run_of(&values);
        let value = self.state_mut().values().neutral(
            node.head(),
            node.of(),
            Some(Elimination::Apply(arguments)),
        );
        Ok(Some(Stepped::given(at + 1, value)))
    }

    /// An array where code runs that repeats an item a count that was no
    /// closed number as it stood (`luminus_values`, `machine.rs`, `array_at`): its count
    /// computed, and the array again at it, the list where it is a closed
    /// number. In a copy the keys are closed, so `[e; n + 1]` is a list
    /// there. Where the count stays open it is the list of that many
    /// copies, the call of `replicate` the block states it read
    /// (`Known::Replicate`), which is what `[e; n]` is where nothing runs
    /// (`language/values.md`, Lists and arrays): the two are one array.
    /// None where the block states none. Time: the count's weak head, and
    /// the array.
    pub(crate) fn repeated_step(&mut self, spine: &Spine) -> Result<Option<Stepped>, Wrong> {
        let Some(closure) = self.state().region()[spine.lowest()].head().unopened() else {
            return Ok(None);
        };
        let closure = self.state().region()[closure];
        let Some(count) = self.evaluating(|machine, work| machine.repeated_count(work, closure))?
        else {
            return Ok(None);
        };
        let copies = match self.closed_natural(count)? {
            Some(count) => crate::evaluate::Copies::Closed(count),
            None => {
                let Some((_, replicate)) =
                    self.stated_mention(luminus_terms::Stating::Replicate, None)?
                else {
                    return Ok(None);
                };
                crate::evaluate::Copies::Open { count, replicate }
            }
        };
        match self.evaluating(|machine, work| machine.array_at(work, closure, copies))? {
            Value::Neutral(neutral)
                if self.state().region()[neutral].head().unopened().is_some() =>
            {
                Ok(None)
            }
            value @ (Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Constructed(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_)) => Ok(Some(Stepped::kept(spine, 0, value))),
        }
    }
}
