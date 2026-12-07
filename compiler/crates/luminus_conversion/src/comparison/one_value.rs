//! **Proofs and tokens** (`language/theory.md`, Conversion and equality).
//! Two proofs of one proposition convert, and two values of any type of
//! one value: a token whose former states an instance of `OneValue`, a
//! record of such fields, a function type into one. Whether a type has
//! one value is the walk of the judgment `OneValue` with no fact
//! (`judgment.rs`, `one_value_type`), the one reader of it, which the cut
//! and the mend ask too. It reads no fact in scope: conversion that read
//! hypotheses would be equality reflection, as Lean's
//! `isDefEqUnitLike`, Agda's singleton records and Rocq's `SProp` decide
//! by structure and declaration alone. After the test of one value and
//! before anything is opened, two values that are both known to be such
//! are equal (`single`): a variable by the walk of its type, which is
//! kept; what a member stated to give a
//! proof gives; a call or a field of one of those, by one bit of the
//! neutral. Lean runs its test at the same place and pays an inferred
//! type (`is_def_eq_proof_irrel`, before any reduction since PR #15103);
//! Rocq reads a mark stored on every binder (`kernel/conversion.ml`,
//! `relevanceops.ml`). Here the answer is a bit on a node that exists
//! and a class in a memo. A definition that gives a proof never unfolds,
//! and an argument at a position declared of a proposition is not
//! compared and so never forced (`skipped_positions`), unless it is an
//! unknown the comparison could solve. A proof with no bit, as a `match`
//! that waits, is told last, by its type (`unless_one_value`). What
//! makes it sound: a proposition is told by its sort, which substitution
//! keeps; no term of a proposition is reduced; and what is read out of a
//! proof is what rule 4 allows (`case_on_proof.rs`). Cost: O(1) for each
//! pair of proofs, whatever their size.
//!
//! tidy(as_it_stands): the machine of conversion: a step of a comparison or of a decider's reading:
//! an unknown it meets is noted (`Readings::met`), and the one maker of "apart" or of a refutation
//! answers blocked where its reading met one (`different_after`, `Failure::refuted`)

use crate::comparison::machine::Answer;
use crate::comparison::undecided::Conversion;
use crate::comparison::undecided::Difference;
use crate::layer::Converting;
use crate::rules_only::CallsForRules;
use crate::rules_only::ReadingsForRules;
use crate::rules_only::TelescopeForRules;
use crate::types::walk::Shape;
use crate::value::{Global, Head, Value};
use luminus_terms::Read as _;
use luminus_work::run::{Refusal, Wrong};

impl<'s> Converting<'_, 's> {
    /// Whether a value is known, with no type found, to be of a type
    /// all of whose values convert: a variable of a type known at its head
    /// to have one value (`single_type`), what a lemma or a constructor of a proposition
    /// gives, and a call or a field of one of those. O(1) beside the walk
    /// of the type of a variable, which is kept.
    // tidy(decides plain): a call or a field of a proof is a proof
    pub(super) fn single(&mut self, value: Value) -> Answer<bool> {
        if let Some(node) = value.as_it_stands().application(self.machine.region()) {
            return Ok(self.machine.gives_proof(self.writer, node.global()));
        }
        let head = match value {
            Value::Local(local) => Head::Local(local),
            Value::Neutral(neutral) => {
                let node = self.machine.region()[neutral];
                if !node.plain() {
                    return Ok(false);
                }
                node.head()
            }
            // A member applied is read above.
            Value::Rigid(_)
            | Value::Constructed(_)
            | Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Unknown(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => return Ok(false),
        };
        match head {
            Head::Local(local) => {
                let type_ = self.machine.region()[local].type_();
                match self.single_type(type_) {
                    Ok(one) => Ok(one),
                    Err(Refusal::Stuck(_) | Refusal::Wrong(Wrong::NotAType)) => Ok(false),
                    Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
                }
            }
            Head::Definition(mention) => {
                Ok(self.machine.gives_proof(self.writer, mention.global()))
            }
            Head::Member(rigid) => {
                let global = self.machine.region()[rigid].global();
                Ok(self.machine.gives_proof(self.writer, global))
            }
            Head::Ap(_) | Head::Decided(_) => Ok(true),
            Head::Unknown(_) | Head::Cast(_) | Head::Join(..) | Head::Unopened(_) => Ok(false),
        }
    }

    /// Whether a type is known at its head to have one value: a
    /// proposition by its class, which is kept, and a declared former by
    /// the walk of `OneValue` (`one_value_type`), which there reads its
    /// instance. Any other type of one value, a record or a function type
    /// into one, is told by that walk once two values would differ
    /// (`unless_one_value`): asked here of the type of every variable,
    /// the walk would read every field of every record the comparison
    /// meets, and a chain of records through values to the bound of the
    /// stack. O(1) past the class and the instance.
    pub(crate) fn single_type(&mut self, type_: Value) -> Result<bool, Refusal> {
        let (type_, shape) = self.shape_of(type_)?;
        match shape {
            Shape::Unknown(unknown) => Err(Refusal::Stuck(unknown)),
            Shape::Declared(..) => self.one_value_walk(type_),
            Shape::Sort
            | Shape::Function(_)
            | Shape::Row
            | Shape::Tuple(_)
            | Shape::Former(_)
            | Shape::Ahead(_)
            | Shape::Branches(_)
            | Shape::Waiting => Ok(self.class_of(type_)?.proposition),
        }
    }

    /// The positions of the arguments of a member that are declared of
    /// a proposition or of a declared former of one value: where they start in the region's
    /// run of them, where the member takes `count` arguments and one at
    /// least is such. Found once for each member in a check, O(its
    /// binders).
    pub(super) fn skipped_positions(&mut self, global: Global, count: u32) -> Answer<Option<u32>> {
        let key = (global.source(), global.member());
        if self.work.limits().tuning.shortcuts.kept
            && let Some(kept) = {
                let (memos, work) = (&mut self.kept.memos, &*self.writer);
                memos
                    .skipped
                    .get(key, |unknown| work.solution(unknown).is_none())
            }
        {
            let (start, length, any) = self.machine.values().answer(kept);
            return Ok((any && length == count).then_some(start));
        }
        let reading = self.reading_starts();
        let declared = self.machine.type_by_rule(self.writer, global)?;
        let mut positions = Vec::new();
        if let Some(closure) = self.weak_head(declared)?.as_it_stands().function_type() {
            let mut telescope = self.telescope_of(closure)?;
            while telescope.given() < telescope.count() {
                let type_ = self.parameter(&telescope)?;
                match self.single_type(type_) {
                    Ok(one) => positions.push(one),
                    // Not known yet: nothing is kept.
                    Err(luminus_work::run::Refusal::Stuck(_)) => return Ok(None),
                    Err(
                        luminus_work::run::Refusal::Wrong(wrong)
                        | luminus_work::run::Refusal::Differs(wrong, _),
                    ) => return Err(wrong),
                }
                self.bind(&mut telescope)?;
            }
        }
        let start = self.kept.memos.skipped_positions.len() as u32;
        let (length, any) = (positions.len() as u32, positions.contains(&true));
        self.kept.memos.skipped_positions.extend(positions);
        let reads = self.reads_since(reading);
        self.kept
            .memos
            .skipped
            .keep(key, (start, length, any), reads);
        Ok((any && length == count).then_some(start))
    }

    /// Whether the pair of arguments at a position is not compared: the
    /// position is declared of a proposition, and neither is an unknown
    /// that the comparison could solve.
    pub(super) fn skips(&self, skipped: Option<u32>, position: u32, pair: [Value; 2]) -> bool {
        skipped.is_some_and(|start| {
            self.kept.memos.skipped_positions[(start + position) as usize]
                && !pair
                    .iter()
                    .any(|value| value.as_it_stands().unknown().is_some())
        })
    }

    /// What two values that wait and differ as written come to: equal
    /// where their type has one value.
    pub(super) fn unless_one_value<A: Difference>(
        &mut self,
        written: Conversion<A>,
        waiting: Value,
    ) -> Answer<Conversion<A>> {
        if !written.differs() {
            return Ok(written);
        }
        let one = self.waits_at_one_value(waiting)?;
        Ok(self.equal_if(one))
    }

    /// Whether a value that waits is of a type of one value, read off
    /// its type as a comparison finds it (`type_of_waiting`): what makes
    /// two values that wait one (`unless_one_value`), and so what no
    /// value is read as an occurrence of (`occurs_as`). False where its
    /// type is not found.
    // tidy(decides type_of_waiting): whether the type of a value that waits has one value, which
    // conversion and an occurrence ask alike
    pub(super) fn waits_at_one_value(&mut self, waiting: Value) -> Answer<bool> {
        let Some(type_) = self.type_of_waiting(waiting)? else {
            return Ok(false);
        };
        self.one_value_type(type_)
    }

    /// The type of a value that waits: that of its head, then one step
    /// for each elimination. None where the head is an unknown. O(the
    /// eliminations) the first time for a neutral, O(1) after.
    /// The type a declared member gives at its arguments; none where
    /// it is applied and its type is no function type.
    pub(crate) fn member_gives(&mut self, rigid: crate::value::Rigid) -> Answer<Option<Value>> {
        let member = self.machine.region()[rigid];
        let declared = self.machine.declared_type(self.writer, member.mention())?;
        let Some(given) = member.arguments() else {
            return Ok(Some(declared));
        };
        let Some(closure) = self.weak_head(declared)?.as_it_stands().function_type() else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        for position in 0..given.count() {
            let argument = self.machine.region().argument(given, position);
            self.give(&mut telescope, argument.ok_or(Wrong::malformed())?)?;
        }
        match self.call_result(Value::Rigid(rigid), &telescope) {
            Ok(result) => Ok(Some(result)),
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
            Err(Refusal::Stuck(_)) => Ok(None),
        }
    }
}
