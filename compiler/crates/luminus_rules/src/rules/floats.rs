//! The rules that read a float literal: whether a value is `bits_of` of a
//! variable, and the row of `Equal` at two literals. What a float literal
//! is as a value is `luminus_values`' (`floats.rs`).
//!
//! Time: O(1) to read a literal, beside the steps that open it.

use luminus_terms::{Declaration, Known, NumberOf, Stating};

use crate::rules::check::Check;
use crate::rules::run::Wrong;
use crate::rules::value::{Elimination, Global, Head, LiteralNode, RigidNode, Value};

impl<'s> Check<'s> {
    /// The float literal a value is, read at its weak head: `from_bits`
    /// at a precision and a closed word, projected to its float. None for
    /// any other value.
    pub(crate) fn float_literal(&mut self, value: Value) -> Result<Option<Vec<u32>>, Wrong> {
        let value = self.weak_head(value)?;
        Ok(self.state.float_bits(&self.work, value))
    }

    /// Whether a value is `bits_of` of a variable: the member stated
    /// `BitsOf`, at the variable last. The member stated `FromBits` of it,
    /// which the block in work states it read (`Check::stated_mention`).
    pub(crate) fn reads_bits_of(
        &mut self,
        value: Value,
        variable: Value,
    ) -> Result<Option<Global>, Wrong> {
        let Value::Neutral(neutral) = self.state.force(&self.work, value)? else {
            return Ok(None);
        };
        let node = self.state.region.neutrals[neutral.0];
        let (None, Some(Elimination::Apply(arguments)), Head::Member(rigid)) =
            (node.of, node.elimination, node.head)
        else {
            return Ok(None);
        };
        let global = self.state.region.rigids[rigid.0].global();
        if !matches!(
            self.known_name(global),
            Some(Known::NumberOf {
                number: NumberOf::Bits,
                ..
            })
        ) {
            return Ok(None);
        }
        if arguments.count == 0 {
            return Ok(None);
        }
        let read = self
            .state
            .region
            .value(arguments.start + arguments.count - 1)
            .ok_or(Wrong::Malformed)?;
        if self.state.force(&self.work, read)? != variable {
            return Ok(None);
        }
        let Some(of) = self.state.block_of(global) else {
            return Ok(None);
        };
        let from_bits = self.stated_mention(Stating::FromBits, Some((of, global.member)))?;
        Ok(from_bits.map(|(from_bits, _)| from_bits))
    }

    /// The float literal of `from_bits` at a precision and the bits a
    /// closed number spells; none where the number does not fit the
    /// width of the precision.
    pub(crate) fn float_of_bits(
        &mut self,
        from_bits: Global,
        precision: Value,
        bits: &[u32],
    ) -> Result<Option<Value>, Wrong> {
        if !matches!(
            self.state.declaration(&self.work, from_bits),
            Some(Declaration::External { .. })
        ) {
            return Ok(None);
        }
        let mention = self.state.by_rule(from_bits)?;
        let declared = self.state.declared_type(&self.work, mention)?;
        let Value::FunctionType(closure) = self.weak_head(declared)? else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        self.give(&mut telescope, precision)?;
        let word_type = self.parameter(&telescope)?;
        let fits = match self.numeric(word_type) {
            Ok(crate::rules::numbers::Numeric::Fixed {
                signed: Some(false),
                bits: Some(width),
            }) => luminus_structures::natural::bits(bits) <= u64::from(width),
            Ok(_) => false,
            Err(crate::rules::run::Refusal::Stuck(_)) => false,
            Err(
                crate::rules::run::Refusal::Wrong(wrong)
                | crate::rules::run::Refusal::Differs(wrong, _),
            ) => return Err(wrong),
        };
        if !fits {
            return Ok(None);
        }
        let magnitude = self.state.magnitude(bits)?;
        let word = self.state.region.literal(LiteralNode::Word {
            of: word_type,
            negative: false,
            magnitude,
        });
        let function = self.state.region.rigid(RigidNode {
            mention,
            arguments: None,
        });
        let arguments = self.state.run_of(&[precision, word]);
        let call =
            self.state
                .eliminate_value(&self.work, function, Elimination::Apply(arguments))?;
        Ok(Some(self.state.eliminate_value(
            &self.work,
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
