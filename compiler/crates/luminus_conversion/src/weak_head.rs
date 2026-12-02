//! Weak head: a value opened to its head as conversion opens it, by
//! evaluation and by the steps a rule that compares takes
//! (`compared_step`), the rules of computation in force included.
//!
//! Time: O(the steps taken) within the bounds of the check. Space: the
//! values made.

use crate::computation::OnTheWay;
use crate::layer::Converting;
use crate::value::Value;
use luminus_terms::Unknown;
use luminus_work::for_rules::WorkForRules;
use luminus_work::layer::Nesting;
use luminus_work::run::Wrong;

impl<'s> Converting<'s> {
    /// The value with definitions opened until its head is none, and a
    /// call that is then stuck read by a rule of computation.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn weak_head(&mut self, value: Value) -> Result<Value, Wrong> {
        let mut from = value;
        loop {
            // What the neutral is found whole by rests on all that is read
            // from here (`spine.rs`, Whole).
            let start = self.reading_starts();
            let mut value = self.evaluating(|machine, work| machine.weak_head(work, from))?;
            // A call opened on the way that a rule reads
            // (`computation.rs`), and whether the rules were asked of the
            // value it waits as.
            let mut asked = true;
            if self.rules_of_computation().any() && self.is_stuck(value) {
                match self.nested(|check| check.read_on_the_way(from, value))? {
                    OnTheWay::Read(read) => {
                        from = read;
                        continue;
                    }
                    OnTheWay::Reached => {}
                    OnTheWay::Ended(_) => asked = false,
                }
            }
            // A cast at the head, a `match` on a proof and a call of a
            // declared function whose result names its value are opened
            // by rules that compare (`Check::compared_step`).
            let neutral = match value {
                Value::Neutral(neutral) => neutral,
                // A call of a declared function used whole is a rigid
                // value, opened by the same rule.
                Value::Rigid(rigid) => match self.nested(|check| {
                    let member = check.state().region()[rigid];
                    check.declared_value(value, member)
                })? {
                    Some(computed) => {
                        from = computed;
                        continue;
                    }
                    None => return Ok(value),
                },
                Value::Sort(..)
                | Value::Constructed(_)
                | Value::FunctionType(_)
                | Value::Function(_)
                | Value::TupleType(_)
                | Value::Tuple(_)
                | Value::Local(_)
                | Value::Unknown(_)
                | Value::Suspended(_)
                | Value::Over(_)
                | Value::Literal(_) => return Ok(value),
            };
            // A neutral found to open by nothing is told so again while
            // nothing it read changed (`Region::stuck`).
            if self.state().waits_on_its_head(self.work(), neutral)
                || self.evaluating(|machine, work| machine.waits(work, neutral, true))
            {
                return Ok(value);
            }
            let stepped = self.compared_step(neutral)?;
            match stepped {
                Some(stepped) => from = stepped,
                None => {
                    // Nothing opens it where the rules were asked of it,
                    // or none is in force on its head.
                    if asked || !self.rules_on_head(neutral) {
                        self.waits_whole(neutral, start);
                    }
                    value = Value::Neutral(neutral);
                    return Ok(value);
                }
            }
        }
    }

    /// The unknown a value waits on, where its head, with definitions
    /// opened, is one: what a driver asks before a rule that reads the
    /// head of a type.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn waits_on(&mut self, value: Value) -> Result<Option<Unknown>, Wrong> {
        let start = self.reading_starts();
        let weak = self.weak_head(value)?;
        // A rule that would read the head once an unknown is solved.
        Ok(self.state().flexible(weak).or(self.rests_on(start).unknown))
    }
}
