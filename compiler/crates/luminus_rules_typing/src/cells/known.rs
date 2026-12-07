//! The families of tokens a cut reads through a known instance
//! (`Divisible`, `Shelled`), and whether a call is one instruction.
//!
//! Time: O(the binders of the former). Space: none.

use crate::kernel::layer::Typing;
use crate::value::Value;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_use_count::log::Instructed;
use luminus_terms::Instruction;
use luminus_terms::Known;

impl<'s> Typing<'_, 's> {
    /// The family of a type `Divisible(family)`, where its head is stated
    /// `Known::Divisible`. O(1) past its weak head.
    pub(super) fn divisible_family(&mut self, type_: Value) -> Rule<Option<Value>> {
        let Some(node) = self
            .converting()
            .settled_head(type_)?
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        if self.converting().known_name(node.global()) != Some(Known::Divisible) {
            return Ok(None);
        }
        let arguments = node.given();
        if arguments.count() != 1 {
            return Ok(None);
        }
        Ok(Some(self.converting().argument_at(arguments, 0)?))
    }

    /// The family of a type `Shelled(family)`, where its head is stated
    /// `Known::Shelled`. O(1) past its weak head.
    ///
    /// # Errors
    ///
    /// The bound of the check, and the wait where its head is not known yet.
    pub fn shelled_family(&mut self, type_: Value) -> Rule<Option<Value>> {
        let Some(node) = self
            .converting()
            .settled_head(type_)?
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        if self.converting().known_name(node.global()) != Some(Known::Shelled) {
            return Ok(None);
        }
        let arguments = node.given();
        if arguments.count() != 1 {
            return Ok(None);
        }
        Ok(Some(self.converting().argument_at(arguments, 0)?))
    }

    /// What a callee is to an atomic region, where it is more than a
    /// call that runs: a machine operation on values, which its
    /// declaration states (`Declaration::External`, `on_values`), or what
    /// its role states, with the address a sequential instruction is
    /// given (`Known::Instruction`). O(1).
    pub(crate) fn instruction(
        &mut self,
        callee: crate::forms::call::Callee,
        telescope: &luminus_rules_conversion::telescope::Telescope,
    ) -> Result<Option<Instructed>, Wrong> {
        // The region judges only calls that run, and an instruction is
        // no erased function: an erased callee not known yet is none.
        let callee = match callee {
            crate::forms::call::Callee::Known(callee) => callee,
            crate::forms::call::Callee::ErasedUnknown => return Ok(None),
        };
        let Some(rigid) = callee.member_applied(self.machine.region()) else {
            return Ok(None);
        };
        let global = rigid.global();
        if let Some((_, _, _, _, _, true)) = self
            .machine
            .declaration(self.writer, global)
            .and_then(luminus_terms::Declaration::external)
        {
            return Ok(Some(Instructed::OnValues));
        }
        let Some(Known::Instruction(instruction)) = self.converting().known_name(global) else {
            return Ok(None);
        };
        let at = match instruction {
            Instruction::Sequential { at } => {
                let given = self.converting().given(telescope);
                (u32::from(at) < given.count())
                    .then(|| self.machine.region().argument(given, u32::from(at)))
                    .flatten()
            }
            Instruction::Atomic | Instruction::Observation | Instruction::Resolution => None,
        };
        Ok(Some(Instructed::Named(instruction, at)))
    }
}
