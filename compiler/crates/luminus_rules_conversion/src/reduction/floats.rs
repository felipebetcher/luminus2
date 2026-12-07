//! The rules that read a float literal: whether a value is `bits_of` of a
//! variable, and the row of `Equal` at two literals. What a float literal
//! is as a value is `luminus_values`' (`floats.rs`).
//!
//! Time: O(1) to read a literal, beside the steps that open it.
//!
//! tidy(as_it_stands): a step of a comparison or of a decider's reading: an unknown it meets is
//! noted (`Readings::met`), and the one maker of "apart" or of a refutation answers blocked where its
//! reading met one (`different_after`, `Failure::refuted`)

use crate::rules_only::KnownForRules;
use crate::rules_only::TelescopeForRules;
use luminus_terms::{Declaration, Known, NumberOf, Stating};

use crate::layer::Converting;
use crate::value::{Elimination, Global, LiteralNode, RigidNode, Value};
use luminus_rules_block_in_work::run::Wrong;

impl<'s> Converting<'_, 's> {
    /// Whether a value is `bits_of` of a variable: the member stated
    /// `BitsOf`, at the variable last. The member stated `FromBits` of it,
    /// which the block in work states it read (`Check::stated_mention`).
    pub(super) fn reads_bits_of(
        &mut self,
        value: Value,
        variable: Value,
    ) -> Result<Option<Global>, Wrong> {
        let Some(neutral) = self
            .machine
            .force(self.writer, value)?
            .as_it_stands()
            .neutral()
        else {
            return Ok(None);
        };
        let node = self.machine.region()[neutral];
        let (None, Some(arguments), Some(rigid)) = (
            node.of(),
            node.elimination().and_then(Elimination::arguments),
            node.head().member(),
        ) else {
            return Ok(None);
        };
        let global = self.machine.region()[rigid].global();
        if !matches!(
            self.known_name(global),
            Some(Known::NumberOf {
                number: NumberOf::Bits,
                ..
            })
        ) {
            return Ok(None);
        }
        if arguments.count() == 0 {
            return Ok(None);
        }
        let read = self
            .machine
            .region()
            .argument(arguments, arguments.count() - 1)
            .ok_or(Wrong::malformed())?;
        if self.machine.force(self.writer, read)? != variable {
            return Ok(None);
        }
        let Some(of) = self.machine.block_of(global) else {
            return Ok(None);
        };
        let from_bits = self.stated_mention(Stating::FromBits, Some((of, global.member())))?;
        Ok(from_bits.map(|(from_bits, _)| from_bits))
    }

    /// The float literal of `from_bits` at a precision and the bits a
    /// closed number spells; none where the number does not fit the
    /// width of the precision.
    pub(super) fn float_of_bits(
        &mut self,
        from_bits: Global,
        precision: Value,
        bits: &[u32],
    ) -> Result<Option<Value>, Wrong> {
        if !self
            .machine
            .declaration(self.writer, from_bits)
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(None);
        }
        let mention = self.machine.by_rule(from_bits)?;
        let declared = self.machine.declared_type(self.writer, mention)?;
        let Some(closure) = self.weak_head(declared)?.as_it_stands().function_type() else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        self.give(&mut telescope, precision)?;
        let word_type = self.parameter(&telescope)?;
        let fits = match self.numeric(word_type) {
            Ok(crate::arithmetic::numbers::Numeric::Fixed {
                signed: Some(false),
                bits: Some(width),
            }) => luminus_structures::natural::bits(bits) <= u64::from(width),
            Ok(_) => false,
            Err(luminus_rules_block_in_work::run::Refusal::Stuck(_)) => false,
            Err(
                luminus_rules_block_in_work::run::Refusal::Wrong(wrong)
                | luminus_rules_block_in_work::run::Refusal::Differs(wrong, _),
            ) => return Err(wrong),
        };
        if !fits {
            return Ok(None);
        }
        let magnitude = self.machine.magnitude(bits)?;
        let word = self.machine.values().literal(LiteralNode::Word {
            of: word_type,
            negative: false,
            magnitude,
        });
        let function = self
            .machine
            .member_at(self.writer, RigidNode::new(mention, None))?;
        let arguments = self.machine.run_of(&[precision, word]);
        let call =
            self.machine
                .eliminate_value(self.writer, function, Elimination::Apply(arguments))?;
        Ok(Some(self.machine.eliminate_value(
            self.writer,
            call,
            Elimination::Project(0),
        )?))
    }

    /// Whether two float literals are one value: their bits are. None
    /// where either is no literal.
    pub(crate) fn same_float(&mut self, left: Value, right: Value) -> Result<Option<bool>, Wrong> {
        let (Some(left), Some(right)) = (self.float_literal(left)?, self.float_literal(right)?)
        else {
            return Ok(None);
        };
        Ok(Some(left == right))
    }
}

/// What of `floats.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait FloatsForRules<'s> {
    /// The float literal a value is, read at its weak head: `from_bits`
    /// at a precision and a closed word, projected to its float. None for
    /// any other value.
    fn float_literal(&mut self, value: Value) -> Result<Option<Vec<u32>>, Wrong>;
}

impl<'s> FloatsForRules<'s> for Converting<'_, 's> {
    fn float_literal(&mut self, value: Value) -> Result<Option<Vec<u32>>, Wrong> {
        let value = self.weak_head(value)?;
        Ok(self.machine.float_bits(self.writer, value))
    }
}
