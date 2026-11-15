//! Floats as values (`language/values.md`, Literals and What the checker
//! evaluates; `language/memory.md`, Floats).
//!
//! **A float literal** is `from_bits(precision, bits).x` at a closed word:
//! the float of those bits, a value form, which nothing opens
//! (`Known::FromBits`). So the kernel reads nothing of a decimal, and two
//! float literals are one value where their bits are.
//!
//! **What computes on one.** `bits_of` of a float literal is its bits,
//! a step of the machine as the number of a word is
//! (`Computed::BitsOf`, `numbers.rs`, `operate`). A declared function whose result is a float and an
//! equation that names its bits, `(r: Float(p), same: P(r))` with `P(r)`
//! coming to `Equal(bits_of(r), n)` at a closed `n`, is the float literal
//! of `n` and a new variable for the proof (`equation.rs`, as the result
//! of a fixed integer is named by its number). `from_bits` itself names
//! its result so, and is left as written: it is the literal. So
//! `to_bits`, the arithmetic, `negation` and the conversions compute on
//! literals, from what `floats.lus` defines of their bits, and the
//! kernel trusts nothing of IEEE-754.
//!
//! **The row of `Equal`** at two float literals is `Unit` where their bits
//! are one and `Empty` where they differ.
//!
//! Time: O(1) to read a literal, beside the steps that open it. Space: the
//! values of the call and of the projection.

use luminus_terms::{Computed, Declaration, Known};

use crate::rules::check::Check;
use crate::rules::evaluate::State;
use crate::rules::run::{Part, Run, Wrong};
use crate::rules::value::{Elimination, Global, Head, LiteralNode, RigidNode, Value};

impl<'s, U: Copy + Eq + Ord + std::hash::Hash + std::fmt::Debug> State<'s, U> {
    /// The bits of a float literal, a value opened as far as evaluation
    /// opens it: `from_bits` at a precision and a closed word, projected
    /// to its float. None for any other value. O(1).
    pub(crate) fn float_bits<R: Run<'s, Unknown = U>>(
        &mut self,
        run: &R,
        value: Value<U>,
    ) -> Option<Vec<u32>> {
        let Value::Neutral(neutral) = value else {
            return None;
        };
        let node = self.region.neutrals[neutral.0];
        if !matches!(node.elimination, Some(Elimination::Project(0))) {
            return None;
        }
        // The call, as the rigid of the member at its arguments or the
        // member applied.
        let (rigid, arguments) = match (node.of, node.head) {
            (None, Head::Member(rigid)) => (rigid, self.region.rigids[rigid.0].arguments?),
            (Some(of), Head::Member(rigid)) => {
                let call = self.region.neutrals[of.0];
                match (call.of, call.elimination) {
                    (None, Some(Elimination::Apply(arguments)))
                        if self.region.rigids[rigid.0].arguments.is_none() =>
                    {
                        (rigid, arguments)
                    }
                    _ => return None,
                }
            }
            _ => return None,
        };
        let global = self.region.rigids[rigid.0].global();
        if !matches!(self.known(run, global), Some(Known::FromBits { .. })) || arguments.count != 2
        {
            return None;
        }
        let Value::Literal(word) = self.region.value(arguments.start + 1)? else {
            return None;
        };
        match self.region.literals[word.0] {
            LiteralNode::Word {
                negative: false,
                magnitude,
                ..
            } => Some(self.region.words(magnitude).to_vec()),
            _ => None,
        }
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The float literal a value is, read at its weak head: `from_bits`
    /// at a precision and a closed word, projected to its float. None for
    /// any other value.
    pub(crate) fn float_literal(
        &mut self,
        value: Value<R::Unknown>,
    ) -> Result<Option<Vec<u32>>, Wrong> {
        let value = self.weak_head(value)?;
        Ok(self.state.float_bits(&self.run, value))
    }

    /// Whether a value is `bits_of` of a variable: the member stated
    /// `BitsOf`, at the variable last. The member stated `FromBits` of it,
    /// which the block in work states it read (`Run::literal_of_bits`).
    pub(crate) fn reads_bits_of(
        &mut self,
        value: Value<R::Unknown>,
        variable: Value<R::Unknown>,
    ) -> Result<Option<Global>, Wrong> {
        let Value::Neutral(neutral) = self.state.force(&self.run, value)? else {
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
            Some(Known::Computed(Computed::BitsOf { .. }))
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
        if self.state.force(&self.run, read)? != variable {
            return Ok(None);
        }
        let Some(of) = self.state.block_of(global) else {
            return Ok(None);
        };
        let Some(mention) = self.run.literal_of_bits(of, global.member) else {
            return Ok(None);
        };
        let from_bits = match self.evaluate(mention, crate::rules::value::Environment::EMPTY)? {
            Value::Rigid(read) => self.state.region.rigids[read.0].global(),
            Value::Neutral(read) => match self.state.region.neutrals[read.0] {
                crate::rules::value::NeutralNode {
                    head: Head::Member(read),
                    elimination: None,
                    ..
                } => self.state.region.rigids[read.0].global(),
                _ => return Err(Wrong::NoRule),
            },
            _ => return Err(Wrong::NoRule),
        };
        match self.known_name(from_bits) {
            Some(Known::FromBits { bits_of }) => {
                let named = self.companion(from_bits, bits_of)?;
                if !self.state.same_global(named, global) {
                    return Err(Wrong::NoRule);
                }
            }
            _ => return Err(Wrong::NoRule),
        }
        Ok(Some(from_bits))
    }

    /// The float literal of `from_bits` at a precision and the bits a
    /// closed number spells; none where the number does not fit the
    /// width of the precision.
    pub(crate) fn float_of_bits(
        &mut self,
        from_bits: Global,
        precision: Value<R::Unknown>,
        bits: &[u32],
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        if !matches!(
            self.state.declaration(&self.run, from_bits, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(None);
        }
        let mention = self.state.by_rule(from_bits)?;
        let declared = self.state.declared_type(&self.run, mention)?;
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
            Err(crate::rules::run::Refusal::Stuck(unknown)) => {
                self.rule_waits.get_or_insert(unknown);
                false
            }
            Err(crate::rules::run::Refusal::Wrong(wrong)) => return Err(wrong),
        };
        if !fits {
            return Ok(None);
        }
        let magnitude = self.state.region.magnitude(bits);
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
                .eliminate_value(&self.run, function, Elimination::Apply(arguments))?;
        Ok(Some(self.state.eliminate_value(
            &self.run,
            call,
            Elimination::Project(0),
        )?))
    }

    /// Whether two float literals are one value: their bits are. None
    /// where either is no literal.
    pub(crate) fn same_float(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Result<Option<bool>, Wrong> {
        let (Some(left), Some(right)) = (self.float_literal(left)?, self.float_literal(right)?)
        else {
            return Ok(None);
        };
        Ok(Some(left == right))
    }
}
