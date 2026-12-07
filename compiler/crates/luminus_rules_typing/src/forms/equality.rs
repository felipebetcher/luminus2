//! The rules of `cast` and `ap` (`language/theory.md`, Conversion and
//! equality), rules whose every premise is a part (`parts.rs`); how a cast
//! computes is conversion's (`conversion/cast.rs`), and `Equal` by its rows
//! is `conversion/equality.rs`.
//!
//! Time: O(1) for each step beside the comparisons it asks. Space: the
//! parts held.

use crate::kernel::layer::Typing;
use crate::kernel::steps::parts::PartAt;
use crate::kernel::steps::parts::PartStep;
use crate::kernel::steps::parts::Parts;
use crate::kernel::typed::Typed;
use crate::kernel::typed::TypedPartsForRules;
use crate::value::Value;
use luminus_rules_block_in_work::builder::Fresh;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::EqualityForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_conversion::telescope::Telescope;
use luminus_rules_use_count::layer::HoldsCountKept;

/// The rule of a `cast` in work, each step with the parts given before
/// it.
pub enum Cast {
    From {
        node: Fresh,
    },
    To {
        node: Fresh,
        from: Typed,
    },
    Proof {
        node: Fresh,
        from: Typed,
        to: Typed,
    },
    Value {
        node: Fresh,
        parts: [Typed; 3],
        to_type: Value,
    },
}

impl crate::kernel::steps::waiting::sealed::Sealed for Cast {}

impl Parts for Cast {
    type Part = CastPart;
    type Read = ();

    fn asked(&self) -> CastPart {
        match self {
            Self::From { .. } => CastPart::From,
            Self::To { .. } => CastPart::To,
            Self::Proof { .. } => CastPart::Proof,
            Self::Value { .. } => CastPart::Value,
        }
    }

    fn reads<'s>(&self, _check: &mut Typing<'_, 's>, _part: &Typed) -> Rule<()> {
        Ok(())
    }

    /// # Errors
    ///
    /// `NotAType`, `Misplaced`, `Mismatch` where the proof is of another
    /// equality, and the unknown a type waits on.
    fn taken<'s>(
        self: Box<Self>,
        check: &mut Typing<'_, 's>,
        part: Typed,
        (): (),
    ) -> Rule<PartStep<Self>> {
        match *self {
            Self::From { node } => {
                check.take(&part)?;
                check.is_sort(part.type_())?;
                let next = Self::To { node, from: part };
                Ok(PartStep::asks(check, Box::new(next), PartAt::Any))
            }
            Self::To { node, from } => {
                check.take(&part)?;
                check.is_sort(part.type_())?;
                let next = Self::Proof {
                    node,
                    from,
                    to: part,
                };
                Ok(PartStep::asks(check, Box::new(next), PartAt::Any))
            }
            Self::Proof { node, from, to } => {
                check.take(&part)?;
                let sides = (check.value(&from)?, check.value(&to)?);
                check
                    .converting()
                    .proves_equal(part.type_(), sides.0, sides.1)?;
                check.count_kept_mut().leave();
                let asked = check.expected(sides.0);
                let next = Self::Value {
                    node,
                    parts: [from, to, part],
                    to_type: sides.1,
                };
                Ok(PartStep::asks(check, Box::new(next), PartAt::Type(asked)))
            }
            Self::Value {
                node,
                parts,
                to_type,
            } => {
                check.take(&part)?;
                let [from, to, proof] = parts;
                let (from, to) = (check.here(&from), check.here(&to));
                let proof = check.here_inferred(&proof)?;
                let value = check.here(&part);
                Ok(PartStep::Typed(check.typed(
                    node,
                    to_type,
                    None,
                    |builder| builder.cast(from, to, proof, value).term(),
                )))
            }
        }
    }
}

/// The rule of an `ap` in work, each step with the parts given before
/// it and what the rule read of them.
pub enum Ap {
    Family {
        node: Fresh,
    },
    Left {
        node: Fresh,
        family: Typed,
        telescope: Telescope,
    },
    Right {
        node: Fresh,
        family: Typed,
        telescope: Telescope,
        left: Typed,
    },
    Proof {
        node: Fresh,
        parts: [Typed; 3],
        sides: [Value; 2],
        sort: Value,
    },
}

impl crate::kernel::steps::waiting::sealed::Sealed for Ap {}

impl Parts for Ap {
    type Part = ApPart;
    type Read = ();

    fn asked(&self) -> ApPart {
        match self {
            Self::Family { .. } => ApPart::Family,
            Self::Left { .. } => ApPart::Left,
            Self::Right { .. } => ApPart::Right,
            Self::Proof { .. } => ApPart::Proof,
        }
    }

    fn reads<'s>(&self, _check: &mut Typing<'_, 's>, _part: &Typed) -> Rule<()> {
        Ok(())
    }

    /// # Errors
    ///
    /// `NotAFunction`, `ArgumentCount`, `NotAType`, `Misplaced`,
    /// `Mismatch`, and the unknown a type waits on.
    fn taken<'s>(
        self: Box<Self>,
        check: &mut Typing<'_, 's>,
        part: Typed,
        (): (),
    ) -> Rule<PartStep<Self>> {
        match *self {
            Self::Family { node } => {
                check.take(&part)?;
                let telescope = check.converting().telescope(part.type_())?;
                if telescope.count() != 1 {
                    return Err(Wrong::ArgumentCount.into());
                }
                let binder = check.converting().parameter(&telescope)?;
                let asked = check.expected(binder);
                let next = Self::Left {
                    node,
                    family: part,
                    telescope,
                };
                Ok(PartStep::asks(check, Box::new(next), PartAt::Type(asked)))
            }
            Self::Left {
                node,
                family,
                telescope,
            } => {
                check.take(&part)?;
                let binder = check.converting().parameter(&telescope)?;
                let asked = check.expected(binder);
                let next = Self::Right {
                    node,
                    family,
                    telescope,
                    left: part,
                };
                Ok(PartStep::asks(check, Box::new(next), PartAt::Type(asked)))
            }
            Self::Right {
                node,
                family,
                mut telescope,
                left,
            } => {
                check.take(&part)?;
                let (one, other) = (check.value(&left)?, check.value(&part)?);
                check.converting().give(&mut telescope, one)?;
                let sort = check.converting().result(&telescope)?;
                check.is_sort(sort)?;
                let next = Self::Proof {
                    node,
                    parts: [family, left, part],
                    sides: [one, other],
                    sort,
                };
                Ok(PartStep::asks(check, Box::new(next), PartAt::Any))
            }
            Self::Proof {
                node,
                parts,
                sides: [one, other],
                sort,
            } => {
                check.take(&part)?;
                check.converting().proves_equal(part.type_(), one, other)?;
                let Some(equality) = check.converting().equality(part.type_())? else {
                    return Err(Wrong::Mismatch.into());
                };
                let applied = check.value(&parts[0])?;
                let mut at = |value| {
                    let given = check.converting().values(&[value]);
                    check.machine.applied(check.writer, applied, given)
                };
                let (at_one, at_other) = (at(one)?, at(other)?);
                let type_ = check
                    .converting()
                    .equal_at(equality.former, sort, at_one, at_other)?;
                check.count_kept_mut().leave();
                let [family, left, right] = parts;
                let family = check.here_inferred(&family)?;
                let (left, right) = (check.here(&left), check.here(&right));
                let proof = check.here_inferred(&part)?;
                Ok(PartStep::Typed(check.typed(node, type_, None, |builder| {
                    builder.ap(family, left, right, proof).term()
                })))
            }
        }
    }
}

/// Which part the rule of a `cast` asks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CastPart {
    /// The type it casts from, where nothing is counted.
    From,
    /// The type it casts to, where nothing is counted.
    To,
    /// The proof that the two are equal, where nothing is counted.
    Proof,
    /// The value, at the type it casts from, where the cast stands.
    Value,
}

/// Which part the rule of an `ap` asks; each stands where nothing is
/// counted.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ApPart {
    /// The family, a function of one binder to a sort.
    Family,
    /// The one side, at the type of the binder.
    Left,
    /// The other side, at the type of the binder.
    Right,
    /// The proof that the two sides are equal.
    Proof,
}

impl<'s> Typing<'_, 's> {
    /// The rule of a `cast`: `from` and `to` are types, the proof is of
    /// an `Equal` of the two, and the value is of `from`. The cast is of
    /// `to`. The three first stand where nothing is counted, and the
    /// value where the cast stands: a cast compiles to its value. Its
    /// first step asks `from` (`Cast`, `parts.rs`).
    ///
    /// The levels of the equality add no fact: the proof is read for its
    /// two sides, in either order, at whatever sort it states them.
    pub fn cast(&mut self, node: Fresh) -> PartStep<Cast> {
        self.count_kept_mut().enter_type();
        PartStep::asks(self, Box::new(Cast::From { node }), PartAt::Any)
    }

    /// The rule of an `ap`: `family` is a function of one binder to a
    /// sort, `left` and `right` are of the type of that binder, and the
    /// proof is of the `Equal` of the two. The `ap` proves the `Equal`,
    /// at that sort, of the family at the one and at the other. Every
    /// part stands where nothing is counted. It states no level of its
    /// own: its type is made here and not typed. Its first step asks the
    /// family (`Ap`, `parts.rs`).
    pub fn ap(&mut self, node: Fresh) -> PartStep<Ap> {
        self.count_kept_mut().enter_erased();
        PartStep::asks(self, Box::new(Ap::Family { node }), PartAt::Any)
    }
}
