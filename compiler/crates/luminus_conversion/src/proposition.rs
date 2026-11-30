//! A `match` on a proof taken by its indices, a step a rule that compares
//! opens (`compared_step`, rule 4).
//!
//! Time: O(the indices). Space: the values of the branch taken.

use crate::evaluate::Arm;
use crate::layer::Converting;
use crate::spine::Spine;
use crate::spine::Stepped;
use crate::value::Elimination;
use crate::value::Value;
use luminus_terms::Declaration;
use luminus_work::for_rules::WorkForRules;
use luminus_work::run::Wrong;

impl<'s> Converting<'s> {
    /// A `match` that waits on a value of a type of one constructor,
    /// where the value is a proof or the constructor has no field: it is
    /// that constructor's branch once the indices of the type of the
    /// value convert with those the constructor fixes, whatever the
    /// value is (`language/theory.md`, Indexed types). With `p:
    /// Equal(a, a)`, `match p { .Reflexivity { v } }` is `v`. A field the
    /// branch binds is that field of the proof, which nothing reads.
    /// Comparing the indices solves no unknown.
    ///
    /// This is the reduction Rocq calls case inversion
    /// (`kernel/cClosure.ml`, `case_inversion`) and Lean K-like
    /// reduction (`src/kernel/inductive.cpp`, `to_cnstr_when_K`). None
    /// where no `match` of the neutral is such, or the indices do not
    /// convert. O(1) for a neutral that holds no `match`; else the type
    /// of the value, which is kept, and one comparison of two types.
    pub(crate) fn match_step(&mut self, spine: &Spine) -> Result<Option<Stepped>, Wrong> {
        if self.state().region()[spine.top()].plain() {
            return Ok(None);
        }
        // The `match` nearest the head: those around it wait on it.
        let innermost = spine.nodes().iter().enumerate().find_map(|(at, &here)| {
            let node = self.state().region()[here];
            match node.elimination() {
                Some(Elimination::Match(closure)) => Some((at, closure, node)),
                _ => None,
            }
        });
        let Some((waiting, closure, node)) = innermost else {
            return Ok(None);
        };
        let Some(scrutinee) = node.eliminated() else {
            return Ok(None);
        };
        let Some(type_) = self.matched_type(scrutinee)? else {
            return Ok(None);
        };
        let Value::Rigid(former) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let former = self.state().region()[former];
        if !matches!(
            self.state().declaration(self.work(), former.global()),
            Some(Declaration::Former { .. })
        ) {
            return Ok(None);
        }
        let [constructor] = self
            .state()
            .constructor_mentions(self.work(), former.mention())[..]
        else {
            return Ok(None);
        };
        let proof = self.is_proposition(type_)?;
        let (telescope, declared) = self.fields_of(former, constructor)?;
        let mut fields = Vec::new();
        let gives = match telescope {
            Some(mut telescope) => {
                while telescope.given() < telescope.count() {
                    if !proof {
                        return Ok(None);
                    }
                    let field = self.evaluating(|machine, work| {
                        machine.project(work, scrutinee, fields.len() as u32)
                    })?;
                    self.give(&mut telescope, field)?;
                    fields.push(field);
                }
                self.result(&telescope)?
            }
            None => declared,
        };
        if !self.converts_as_it_stands(gives, type_)? {
            return Ok(None);
        }
        let closure = self.state().region()[closure];
        let branch = self.evaluating(|machine, work| {
            machine.enter_branch(
                work,
                closure,
                Arm::Constructor(luminus_terms::ConstructorNumber::ONLY),
                &fields,
            )
        })?;
        Ok(Some(Stepped::kept(spine, waiting, branch)))
    }
}
