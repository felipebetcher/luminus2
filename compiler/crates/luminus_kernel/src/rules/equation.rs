//! A declared function computed on literals by the equation of its
//! result (`language/values.md`, What the checker evaluates).
//!
//! **The rule.** A declared function has no body, and a call of it is a
//! head nothing opens (`Head::Member`). Where its result is a value and
//! an equation that names it, `(r: FixedInteger(s, w), same: P(r))`, and
//! `P(r)`, with `r` a new variable, comes to `Equal(T, number(r), n)` or
//! `Equal(T, n, number(r))`, where `number` is the number of an integer
//! of a fixed type (`natural` or `integer`, stated `Computed`) and `n` is
//! a closed number, the call is `(k, p)`: `k` the integer of the type of
//! `r` whose number is `n`, where the type has one, and `p` a new
//! variable of the type `P(k)`, a proof, which nothing reads. The
//! number of an integer of a fixed type is one to one within its range,
//! so the equation names one value: the call computes to what the type
//! of the declared function already says it gives, and the rule trusts
//! nothing else of the library. Whatever the declared function is
//! called, this reads it by the shape of its type alone; the `fits` it
//! owes is a proof it was given, and a result outside the range of the
//! type leaves the call stuck.
//!
//! The arguments are read through the equation: where one is no
//! literal, `n` is not closed and the call stays as it is. So a sum, a
//! difference, a product, a quotient, a remainder and a conversion of
//! the fixed integers compute on literals, and an operation of bits on
//! a signed type, whose equation reads its result through `pattern`,
//! does not.
//!
//! **Where it is read.** A rule that compares reads it, as a rule of
//! computation is read (`computation.rs`): `Check::weak_head` asks it of
//! a value that waits on such a call, through the projections and the
//! `match` on it, and evaluation alone does not.
//!
//! Time: the binders of the declared type, and the steps that read the
//! equation. Space: the values those make.

use luminus_terms::{Computed, Declaration, Known};

use crate::rules::check::Check;
use crate::rules::run::{Part, Run, Wrong};
use crate::rules::typing::Numeric;
use crate::rules::value::{Elimination, Head, LiteralNode, Neutral, Value};

impl<'s, R: Run<'s>> Check<'s, R> {
    /// A value that waits on a call of a declared function whose result
    /// names its value, with the call computed and what waits on it
    /// eliminated again; none where it is no such value.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub(crate) fn equation_step(
        &mut self,
        neutral: Neutral<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        // The call at the bottom of the spine, and what waits on it.
        let mut eliminations = Vec::new();
        let mut at = neutral;
        // A declared member is called by an elimination of the member
        // alone, or stands at its arguments under what eliminates it.
        let (rigid, arguments) = loop {
            let node = self.state.region.neutrals[at.0];
            match (node.of, node.elimination, node.head) {
                (None, Some(elimination), Head::Member(rigid)) => {
                    match (self.state.region.rigids[rigid.0].arguments, elimination) {
                        (Some(arguments), _) => {
                            eliminations.push(elimination);
                            break (rigid, arguments);
                        }
                        (None, Elimination::Apply(arguments)) => break (rigid, arguments),
                        (None, _) => return Ok(None),
                    }
                }
                (Some(of), Some(elimination), _) => {
                    eliminations.push(elimination);
                    at = of;
                }
                _ => return Ok(None),
            }
        };
        let member = self.state.region.rigids[rigid.0];
        if !matches!(
            self.state.declaration(&self.run, member.global, Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(None);
        }
        let type_ = self
            .state
            .declared_type(&self.run, member.global, member.at, member.site)?;
        let Value::FunctionType(closure) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() != arguments.count {
            return Ok(None);
        }
        for position in 0..arguments.count {
            let argument = self
                .state
                .region
                .value(arguments.start + position)
                .ok_or(Wrong::Malformed)?;
            self.give(&mut telescope, argument)?;
        }
        let result = self.result(&telescope)?;
        let named = self.named_by_equation(result);
        let Some(computed) = named? else {
            return Ok(None);
        };
        let mut value = computed;
        while let Some(elimination) = eliminations.pop() {
            value = self.state.eliminate_value(&self.run, value, elimination)?;
        }
        Ok(Some(value))
    }

    /// The value of a result type `(r: FixedInteger(s, w), same: P(r))`
    /// whose equation names `r`, as the top of the module says.
    fn named_by_equation(
        &mut self,
        result: Value<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let Value::TupleType(closure) = self.weak_head(result)? else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() != 2 {
            return Ok(None);
        }
        let word_type = self.parameter(&telescope)?;
        let (signed, bits) = match self.numeric(word_type) {
            Ok(Numeric::Fixed {
                signed: Some(signed),
                bits: Some(bits),
            }) => (signed, bits),
            // A sign or a width not known yet: a comparison that asked
            // waits on it.
            Err(crate::rules::run::Refusal::Stuck(unknown)) => {
                self.rule_waits.get_or_insert(unknown);
                return Ok(None);
            }
            Err(crate::rules::run::Refusal::Wrong(wrong)) => return Err(wrong),
            Ok(_) => return Ok(None),
        };
        let variable = self.bind(&mut telescope)?;
        let equation = self.parameter(&telescope)?;
        let Some(equal) = self.equality(equation)? else {
            return Ok(None);
        };
        let (left, right) = (equal.left, equal.right);
        let number = if self.reads_number_of(left, variable)? {
            right
        } else if self.reads_number_of(right, variable)? {
            left
        } else {
            return Ok(None);
        };
        let Some((negative, magnitude)) = self.closed_integer(number)? else {
            // A number that waits on an unknown may be closed once it is
            // solved: a comparison that asked waits on it.
            if let Some(unknown) = self.unknown_held(number)? {
                self.rule_waits.get_or_insert(unknown);
            }
            return Ok(None);
        };
        if !fits(signed, bits, negative, &magnitude) {
            return Ok(None);
        }
        let magnitude = self.state.region.magnitude(&magnitude);
        let word = self.state.region.literal(LiteralNode::Word {
            of: word_type,
            negative,
            magnitude,
        });
        // The proof is a new variable of the equation at the value.
        let mut at_value = self.telescope_of(closure)?;
        self.give(&mut at_value, word)?;
        let proof_type = self.parameter(&at_value)?;
        let proof = self.state.region.local(proof_type);
        let fields = self.state.run_of(&[word, proof]);
        Ok(Some(self.state.region.tuple(fields)))
    }

    /// Whether a value is the number of a variable of a fixed integer
    /// type: `natural` or `integer` of it.
    fn reads_number_of(
        &mut self,
        value: Value<R::Unknown>,
        variable: Value<R::Unknown>,
    ) -> Result<bool, Wrong> {
        let Value::Neutral(neutral) = self.state.force(&self.run, value)? else {
            return Ok(false);
        };
        let node = self.state.region.neutrals[neutral.0];
        let (None, Some(Elimination::Apply(arguments)), Head::Member(rigid)) =
            (node.of, node.elimination, node.head)
        else {
            return Ok(false);
        };
        let global = self.state.region.rigids[rigid.0].global;
        if !matches!(
            self.known_name(global),
            Some(Known::Computed(
                Computed::NaturalOf { .. } | Computed::IntegerOf { .. }
            ))
        ) || arguments.count == 0
        {
            return Ok(false);
        }
        let read = self
            .state
            .region
            .value(arguments.start + arguments.count - 1)
            .ok_or(Wrong::Malformed)?;
        Ok(self.state.force(&self.run, read)? == variable)
    }
}

/// Whether an integer is within the range of a fixed sign and width:
/// from zero to below `2^bits` unsigned, and from `-2^(bits-1)` to below
/// `2^(bits-1)` signed. O(the words).
fn fits(signed: bool, bits: u32, negative: bool, magnitude: &[u32]) -> bool {
    use luminus_structures::natural;
    let width = if signed { bits - 1 } else { bits };
    let limit = natural::shifted_left(&[1], u64::from(width));
    match (signed, negative) {
        (false, true) => false,
        (_, false) => natural::compare(magnitude, &limit).is_lt(),
        (true, true) => natural::compare(magnitude, &limit).is_le(),
    }
}
