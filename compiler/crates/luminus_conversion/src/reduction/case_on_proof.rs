//! A case on a proof taken by its indices, a step a rule that compares
//! opens (`compared_step`, rule 4).
//!
//! Time: O(the indices). Space: the values of the branch taken.
//!
//! tidy(as_it_stands): a step of a comparison or of a decider's reading: an unknown it meets is
//! noted (`Region::met`), and the one maker of "apart" or of a refutation answers blocked where its
//! reading met one (`different_after`, `Failure::refuted`)

use crate::layer::Converting;
use crate::reduction::spine::Spine;
use crate::reduction::spine::Stepped;
use crate::value::Elimination;
use luminus_terms::Declaration;
use luminus_work::for_rules::WorkForRules;
use luminus_work::run::Wrong;

impl<'s> Converting<'s> {
    /// A case that waits on a value of a type of one constructor, where
    /// the value is a proof or the constructor has no field: it is that
    /// constructor's arm once the indices of the type of the value
    /// convert with those the constructor fixes, whatever the value is
    /// (`language/theory.md`, Indexed types), its branch or the rest of
    /// its sequence. With `p: Equal(a, a)`, `match p { .Reflexivity { v }
    /// }` is `v`. A field the arm binds is that field of the proof, which
    /// nothing reads. Comparing the indices solves no unknown.
    ///
    /// This is the reduction Rocq calls case inversion
    /// (`kernel/cClosure.ml`, `case_inversion`) and Lean K-like
    /// reduction (`src/kernel/inductive.cpp`, `to_cnstr_when_K`). None
    /// where no case of the neutral is such, or the indices do not
    /// convert. O(1) for a neutral that holds no case; else the type of
    /// the value, which is kept, and one comparison of two types.
    // tidy(decides plain): a neutral that holds no case has no case to take by its indices
    pub(crate) fn case_step(&mut self, spine: &Spine) -> Result<Option<Stepped>, Wrong> {
        if self.state().region()[spine.top()].plain() {
            return Ok(None);
        }
        // The case nearest the head: those around it wait on it.
        let innermost = spine.nodes().iter().enumerate().find_map(|(at, &here)| {
            let node = self.state().region()[here];
            match node.elimination() {
                Some(elimination @ Elimination::Case(..)) => Some((at, elimination, node)),
                _ => None,
            }
        });
        let Some((waiting, elimination, node)) = innermost else {
            return Ok(None);
        };
        let Some(scrutinee) = node.eliminated() else {
            return Ok(None);
        };
        let Some(type_) = self.matched_type(scrutinee)? else {
            return Ok(None);
        };
        let Some(former) = self
            .weak_head(type_)?
            .as_it_stands()
            .member_applied(self.state().region())
        else {
            return Ok(None);
        };
        if !self
            .state()
            .declaration(self.work(), former.global())
            .and_then(Declaration::former)
            .is_some()
        {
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
        let Some((stopped, cursor)) = elimination.case() else {
            return Err(Wrong::malformed());
        };
        let only = (luminus_terms::ConstructorNumber::ONLY, fields.len());
        let arm = self.evaluating(|machine, work| {
            let value = machine.of_constructor(work, former, constructor, &fields)?;
            machine.case_taken(work, (stopped, cursor), only, value)
        })?;
        Ok(Some(Stepped::kept(spine, waiting, arm)))
    }
}
