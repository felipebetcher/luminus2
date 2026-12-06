//! Floats as values (`language/values.md`, Literals and What the checker
//! evaluates; `language/memory.md`, Floats).
//!
//! **A float literal** is `from_bits(precision, bits).x` at a closed word:
//! the float of those bits, a value form, which nothing opens
//! (`Known::FromBits`). So the rules read nothing of a decimal, and two
//! float literals are one value where their bits are.
//!
//! **What computes on one.** `bits_of` of a float literal is its bits,
//! a step of the machine as the number of a word is
//! (`NumberOf::Bits`, `numbers.rs`, `operate`). A declared function whose result is a float and an
//! equation that names its bits, `(r: Float(p), same: P(r))` with `P(r)`
//! coming to `Equal(bits_of(r), n)` at a closed `n`, is the float literal
//! of `n` and a new variable for the proof (`equation.rs`, as the result
//! of a fixed integer is named by its number). `from_bits` itself names
//! its result so, and is left as written: it is the literal. So
//! `to_bits`, the arithmetic, `negation` and the conversions compute on
//! literals, from what `floats.lus` defines of their bits, and the
//! rules trust nothing of IEEE-754.
//!
//! **The row of `Equal`** at two float literals is `Unit` where their bits
//! are one and `Empty` where they differ.
//!
//! Time: O(1) to read a literal, beside the steps that open it. Space: the
//! values of the call and of the projection.
//!
//! tidy(tests_variant Value): the crate of values, whose machine reads each kind of value it
//! computes

use luminus_terms::{Known, TermBuilder};

use crate::evaluate::State;
use crate::value::{Elimination, Head, LiteralNode, Value};

impl<'s> State<'s> {
    /// The bits of a float literal, a value opened as far as evaluation
    /// opens it: `from_bits` at a precision and a closed word, projected
    /// to its float, the word read through the bindings it names. None
    /// for any other value. O(1) beside the bindings read.
    pub fn float_bits(&mut self, work: &TermBuilder<'s>, value: Value) -> Option<Vec<u32>> {
        let (rigid, arguments) = self.first_of_call(value)?;
        let global = self.region.rigids[rigid.0].global();
        if !matches!(self.known(work, global), Some(Known::FromBits { .. })) || arguments.count != 2
        {
            return None;
        }
        // A name a binding made a closed word is that word: the literal
        // reads the same where the binding stands and where a term
        // writes the binding as its value.
        let mut word = self.region.argument(arguments, 1)?;
        while let Value::Local(local) = word
            && let Some(bound) = self.opened_local(local)
        {
            word = bound;
        }
        let Value::Literal(word) = word else {
            return None;
        };
        match self.region.literals[word.0] {
            LiteralNode::Word {
                negative: false,
                magnitude,
                ..
            } => Some(self.region.words(magnitude).to_vec()),
            LiteralNode::Natural { .. }
            | LiteralNode::Offset { .. }
            | LiteralNode::Word { .. }
            | LiteralNode::List { .. } => None,
        }
    }
    /// A call of a member at its arguments, projected to its first
    /// field: the member as its rigid and the arguments. None for any
    /// other value. O(1).
    #[inline]
    pub fn first_of_call(
        &self,
        value: Value,
    ) -> Option<(crate::value::Rigid, crate::value::Arguments)> {
        let (call, field) = self.field_of_call(value)?;
        (field == 0).then_some((call.member, call.arguments))
    }

    /// A call of a member at its arguments, projected to a field: the
    /// call, and the field. The arguments are those the member holds or
    /// is applied to; a call at runs of arguments is none. O(1).
    pub fn field_of_call(&self, value: Value) -> Option<(Call, u32)> {
        let neutral = value.as_it_stands().neutral()?;
        let node = self.region.neutrals[neutral.0];
        let field = node.elimination.and_then(Elimination::projection)?;
        let call = match (node.of, node.head) {
            (None, Head::Member(rigid)) => Call {
                member: rigid,
                arguments: self.region.rigids[rigid.0].arguments?,
                value: Value::Rigid(rigid),
            },
            (Some(of), Head::Member(rigid)) => {
                let call = self.region.neutrals[of.0];
                match (call.of, call.elimination) {
                    (None, Some(Elimination::Apply(arguments)))
                        if self.region.rigids[rigid.0].arguments.is_none() =>
                    {
                        Call {
                            member: rigid,
                            arguments,
                            value: Value::Neutral(of),
                        }
                    }
                    _ => return None,
                }
            }
            _ => return None,
        };
        Some((call, field))
    }
}

/// A call of a member at its arguments, as a value is projected from.
#[derive(Clone, Copy)]
pub struct Call {
    /// The member, as its rigid.
    pub(crate) member: crate::value::Rigid,
    pub(crate) arguments: crate::value::Arguments,
    /// The call itself.
    pub(crate) value: Value,
}

impl Call {
    #[inline]
    #[must_use]
    pub fn arguments(&self) -> crate::value::Arguments {
        self.arguments
    }

    #[inline]
    #[must_use]
    pub fn member(&self) -> crate::value::Rigid {
        self.member
    }

    #[inline]
    #[must_use]
    pub fn value(&self) -> Value {
        self.value
    }
}
