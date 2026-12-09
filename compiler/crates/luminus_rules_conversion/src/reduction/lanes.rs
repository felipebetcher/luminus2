//! The lanes of a vector (`language/values.md`, What the checker
//! evaluates). A vector is known by its lanes, as an
//! integer is by its number: `lane(v, i)` (`Known::Lane`) of a `v` that
//! is a field of a call of a declared function is what a later field of
//! the call's result states of it, `lane(v, i) == e`, or a function of
//! the index and of propositions to that, with the index given and each
//! proposition proved on closed values as `one_side` proves one
//! (`lane_value`). So `lane` of `splat`, of `insert` and of every
//! operation of `simd.lus` computes at a closed lane by the statement the
//! library declares, and a lane of a vector literal is its item. Each
//! such statement has a condition, the lane below the count or another
//! than the one written, so it is no rule of computation, which
//! conversion reads with no condition (`language/theory.md`, Rules of
//! computation): it is read here, at closed values, where each condition
//! is decided. Where two fields hold, they must give values that convert,
//! or the call stays as it is: no order of the fields shows.
//!
//! Time: the fields of the call's result and their binders, beside the
//! weak head of the vector and the proofs on closed values.
//!
//! tidy(as_it_stands): a step of a comparison or of a decider's reading: an unknown it meets is
//! noted (`Readings::met`), and the one maker of "apart" or of a refutation answers blocked where its
//! reading met one (`different_after`, `Failure::refuted`)

use crate::layer::Converting;
use crate::rules_only::QuestionsForRules;
use crate::rules_only::TelescopeForRules;
use crate::value::{Elimination, Head, Value};
use luminus_rules_block_in_work::run::Wrong;
use luminus_terms::Declaration;
use luminus_values::value::ValueForm;

impl<'s> Converting<'_, 's> {
    /// `lane(v, i)` where `v` is a field of a call of a declared function:
    /// what the statements of that call's result say of the lane, as the
    /// top of the module says. Each field after the vector whose type is
    /// an equation of `lane` at the same arguments, under binders that
    /// are the index and propositions, is read with the index given to
    /// its one binder that is no proposition and each proposition proved
    /// on closed values (`proved_closed`); the other side is the lane.
    /// Where two fields hold, the lane is what they give only where the
    /// two convert, so no order of the fields shows. None where no field
    /// holds. O(the fields and their binders), beside the weak head of
    /// `v` and the proofs.
    pub(super) fn lane_value(
        &mut self,
        lane: crate::value::RigidNode,
        runs: &[crate::value::Arguments],
    ) -> Result<Option<Value>, Wrong> {
        let mut asked = Vec::new();
        for run in runs {
            for position in 0..run.count() {
                asked.push(
                    self.machine
                        .region()
                        .argument(*run, position)
                        .ok_or(Wrong::malformed())?,
                );
            }
        }
        let [.., vector, index] = asked[..] else {
            return Ok(None);
        };
        let vector = self.weak_head(vector)?;
        let Some((call, field)) = self.machine.field_of_call(vector) else {
            return Ok(None);
        };
        let callee = self.machine.region()[call.member()];
        if !self
            .machine
            .declaration(self.writer, callee.global())
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(None);
        }
        let type_ = self.machine.declared_type(self.writer, callee.mention())?;
        let Some(closure) = self.weak_head(type_)?.as_it_stands().function_type() else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        if call.arguments().count() != telescope.count() {
            return Ok(None);
        }
        for position in 0..call.arguments().count() {
            let argument = self
                .machine
                .region()
                .argument(call.arguments(), position)
                .ok_or(Wrong::malformed())?;
            self.give(&mut telescope, argument)?;
        }
        let result = self.result(&telescope)?;
        let Some(closure) = self.weak_head(result)?.as_it_stands().tuple_type() else {
            return Ok(None);
        };
        let mut fields = self.telescope_of(closure)?;
        let mut found: Option<Value> = None;
        let mut position = 0;
        while fields.given() < fields.count() {
            if position > field {
                let statement = self.parameter(&fields)?;
                if let Some(lane_is) = self.lane_stated(lane, &asked, index, statement)? {
                    match found {
                        None => found = Some(lane_is),
                        Some(before) => {
                            if !self.converts_as_it_stands(before, lane_is)? {
                                return Ok(None);
                            }
                        }
                    }
                }
            }
            let value = self.machine.eliminate_value(
                self.writer,
                call.value(),
                Elimination::Project(position),
            )?;
            self.give(&mut fields, value)?;
            position += 1;
        }
        Ok(found)
    }

    /// What a statement of a result says lane `index` is, where it is an
    /// equation of `lane` at the arguments `asked`: under binders, the
    /// index given to the one that is no proposition and each other
    /// proved on closed values; none where it says nothing of that lane.
    fn lane_stated(
        &mut self,
        lane: crate::value::RigidNode,
        asked: &[Value],
        index: Value,
        statement: Value,
    ) -> Result<Option<Value>, Wrong> {
        let equation = match self.weak_head(statement)?.as_it_stands().function_type() {
            Some(closure) => {
                let mut binders = self.telescope_of(closure)?;
                let mut index_given = false;
                while binders.given() < binders.count() {
                    let type_ = self.parameter(&binders)?;
                    if self.is_proposition(type_)? {
                        if !self.proved_closed(type_)? {
                            return Ok(None);
                        }
                        let proof = self.machine.values().local(type_);
                        self.give(&mut binders, proof)?;
                    } else if index_given {
                        return Ok(None);
                    } else {
                        index_given = true;
                        self.give(&mut binders, index)?;
                    }
                }
                self.result(&binders)?
            }
            None => statement,
        };
        let read = self.weak_head(equation)?.as_it_stands();
        let Some(equal) = self.equality_read(read) else {
            return Ok(None);
        };
        for (side, other) in [(equal.left, equal.right), (equal.right, equal.left)] {
            if self.is_lane_at(lane, asked, side)? {
                return Ok(Some(other));
            }
        }
        Ok(None)
    }

    /// Whether a value is a call of `lane` at the arguments `asked`, read
    /// as evaluation opens it: a rule that compares would read the lane
    /// again. O(the arguments, each compared).
    fn is_lane_at(
        &mut self,
        lane: crate::value::RigidNode,
        asked: &[Value],
        side: Value,
    ) -> Result<bool, Wrong> {
        let side = self.machine.force(self.writer, side)?;
        let (rigid, arguments) = match side.as_it_stands() {
            ValueForm::Rigid(rigid) => match self.machine.region()[rigid].arguments() {
                Some(arguments) => (rigid, arguments),
                None => return Ok(false),
            },
            ValueForm::Neutral(neutral) => {
                let node = self.machine.region()[neutral];
                match (node.of(), node.head(), node.elimination()) {
                    (None, Head::Member(rigid), Some(Elimination::Apply(arguments)))
                        if self.machine.region()[rigid].arguments().is_none() =>
                    {
                        (rigid, arguments)
                    }
                    _ => return Ok(false),
                }
            }
            ValueForm::Sort(..)
            | ValueForm::Constructed(_)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => return Ok(false),
        };
        let called = self.machine.region()[rigid].global();
        if !self.machine.same_global(called, lane.global())
            || arguments.count() as usize != asked.len()
        {
            return Ok(false);
        }
        for (position, &wanted) in asked.iter().enumerate() {
            let argument = self
                .machine
                .region()
                .argument(arguments, position as u32)
                .ok_or(Wrong::malformed())?;
            if !self.converts_as_it_stands(argument, wanted)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
