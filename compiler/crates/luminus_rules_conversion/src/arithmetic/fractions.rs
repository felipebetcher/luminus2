//! **A fraction type** (`Known::Fraction`, `Part` and `Rational`) is read
//! at the rational sort: the value of `x` is `top(x) / bottom(x)`. What
//! the reading reads of it rests on the laws the block in work states its
//! holes read (`Check::stated_mention`), each checked by
//! reading its type (`stated_law`), so a law not stated reads less. With
//! the bottoms above zero an order of the type is the fact of the
//! difference, strict for `<`, read also as what its definition says of
//! the cross products (`Said::Same`), since the two say the same; with
//! every top above zero each atom is an unknown above zero, and so is a
//! product of those; with the ratio `fraction` keeps, a function of the
//! type is its rule over its operands (`Operation`, checked by its
//! body), the half `x · 1/2`, a quotient by a number its inverse times the
//! dividend and by another value a new unknown `d` with `d · y = x`, above
//! zero where every top is, and of a type with a sign only where the call
//! is given that its divisor is not zero; a difference of a type with no
//! sign, as `part_rest`, only where the call is given that its second
//! value is below its first, which its body is checked under; an inverse a new unknown above
//! zero with `d · x = 1`, of a type whose every top is above zero, its
//! statement checked at each constructor for a type with a sign; a
//! negation, checked at
//! each constructor of the type to negate the top and keep the bottom,
//! needs only the bottoms above zero; a value written with
//! constructors whose top and bottom compute to closed numbers is their
//! ratio, a rational constant (a form is made whole by the least common
//! multiple of its denominators), and one whose top and bottom are those of
//! a field of another fraction type, or their negation, is that field,
//! as `.Negative(p)` is `-p`. An `Equal` of two values is two facts, and
//! a goal only with their one spelling. The negation of a goal over
//! rationals is strict where the fact was not, and a guarded fact names
//! the integer sort alone.
//!
//! Time: O(the heads read), and for a value written with constructors the
//! words of its top and its bottom.
//!
//! tidy(as_it_stands): the one reader of numbers: a step of a comparison or of a decider's reading:
//! an unknown it meets is noted (`Readings::met`), and the one maker of "apart" or of a refutation
//! answers blocked where its reading met one (`different_after`, `Failure::refuted`)

use crate::arithmetic::polynomials::EXACT_QUOTIENT;
use crate::arithmetic::polynomials::add;
use crate::arithmetic::polynomials::arity;
use crate::arithmetic::polynomials::constant;
use crate::arithmetic::polynomials::constant_of;
use crate::arithmetic::polynomials::multiplied;
use crate::arithmetic::polynomials::product_by_closed;
use crate::arithmetic::polynomials::ratio;
use crate::arithmetic::polynomials::single;
use crate::arithmetic::propositions::facts_of;
use crate::arithmetic::reader::Atoms;
use crate::arithmetic::reader::Extent;
use crate::arithmetic::reader::Polynomial;
use crate::arithmetic::reader::Reader;
use crate::arithmetic::reader::Said;
use crate::arithmetic::reader::Sort;
use crate::arithmetic::reader::Source;
use crate::arithmetic::reader::StandsFor;
use crate::arithmetic::reader::Unread;
use crate::layer::Converting;
use crate::rules_only::ConstructorsForRules;
use crate::rules_only::KnownForRules;
use crate::rules_only::PolynomialsForRules;
use crate::rules_only::TelescopeForRules;
use crate::value::{Global, Value};
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::Wrong;
use luminus_structures::{Integer, Rational};
use luminus_terms::arithmetic::Form;
use luminus_terms::{FractionLaw, Known, LawKind, Operation, Stating};

/// A fraction type a reading met (`Known::Fraction`), and the laws the
/// block in work states its holes read of it (`Check::stated_mention`).
#[derive(Clone, Copy, Debug)]
pub(super) struct FractionSort {
    former: Global,
    /// Its member stated `Fraction`, which its laws, functions and
    /// orders name.
    fraction: Global,
    top: Global,
    bottom: Global,
    signed: bool,
    /// Its order is that of the cross products.
    bottom_positive: bool,
    /// Each atom is above zero.
    top_positive: bool,
    /// A function of it is read by its rule.
    functions: bool,
    /// An `Equal` of two values is read as a goal.
    pub(super) one_spelling: bool,
}

impl<'s> Converting<'_, 's> {
    /// The fraction type a type is, as a sort of the reading: met once,
    /// with the laws the block in work states its holes read of it
    /// (`Check::stated_mention`). None for another type. O(the fractions met).
    pub(super) fn fraction_sort(
        &mut self,
        reader: &mut Reader,
        type_: Value,
    ) -> Result<Option<u32>, Wrong> {
        let Some(node) = self
            .weak_head(type_)?
            .as_it_stands()
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        self.fraction_sort_of(reader, node.global())
    }

    /// The fraction type of a former a reading met, as `fraction_sort`.
    pub(super) fn fraction_sort_of(
        &mut self,
        reader: &mut Reader,
        former: Global,
    ) -> Result<Option<u32>, Wrong> {
        for (place, met) in reader.fractions.iter().enumerate() {
            if self.machine.same_global(met.former, former) {
                return Ok(Some(place as u32));
            }
        }
        // The member stated `Fraction` of it that the block states it
        // read.
        let Some(block) = self.machine.block_of(former) else {
            return Ok(None);
        };
        let Some((fraction, _)) =
            self.stated_mention(Stating::Fraction, Some((block, former.member())))?
        else {
            return Ok(None);
        };
        let Some((_, top, bottom, signed)) = self.fraction_parts(fraction)? else {
            return Ok(None);
        };
        let block = self.machine.block_of(fraction);
        let law = |check: &mut Self, kind| -> Result<Option<FractionLaw>, Wrong> {
            let Some(block) = block else {
                return Ok(None);
            };
            Ok(
                match check.stated_mention(Stating::Law(kind), Some((block, fraction.member())))? {
                    Some((law, _)) => match check.known_name(law) {
                        Some(Known::FractionLaw { law, .. }) => Some(law),
                        _ => None,
                    },
                    None => None,
                },
            )
        };
        let bottom_positive = law(self, LawKind::BottomPositive)?.is_some();
        let top_positive = bottom_positive && law(self, LawKind::TopPositive)?.is_some();
        let functions = bottom_positive
            && match law(self, LawKind::KeepsRatio)? {
                Some(FractionLaw::KeepsRatio { above }) => !above || top_positive,
                _ => false,
            };
        let one_spelling = bottom_positive && law(self, LawKind::OneSpelling)?.is_some();
        reader.fractions.push(FractionSort {
            former,
            fraction,
            top,
            bottom,
            signed,
            bottom_positive,
            top_positive,
            functions,
            one_spelling,
        });
        Ok(Some((reader.fractions.len() - 1) as u32))
    }

    /// An order of a fraction type at two values, where its bottoms are
    /// above zero: the difference of the two, at least or above zero.
    // tidy(decides opened_value): an operand of an order of a fraction type read as a number
    pub(super) fn fraction_order(
        &mut self,
        reader: &mut Reader,
        neutral: crate::value::Neutral,
    ) -> Result<Option<Result<Said, Unread>>, Wrong> {
        let Some((global, operands)) = self.defined_call(reader, neutral)? else {
            return Ok(None);
        };
        let (strict, of) = match self.known_name(global) {
            Some(Known::Operation {
                operation: Operation::Less,
                of,
            }) => (true, of),
            Some(Known::Operation {
                operation: Operation::LessOrEqual { .. },
                of,
            }) => (false, of),
            _ => return Ok(None),
        };
        let [low, high] = operands[..] else {
            return Ok(None);
        };
        let of = self.companion(global, of)?;
        let Some((former, ..)) = self.fraction_parts(of)? else {
            return Ok(None);
        };
        let type_ = Value::rigid(self.machine.bare(former)?);
        let Some(sort) = self.fraction_sort(reader, type_)? else {
            return Ok(None);
        };
        if !self
            .machine
            .same_global(reader.fractions[sort as usize].fraction, of)
        {
            return Ok(None);
        }
        if !reader.fractions[sort as usize].bottom_positive {
            return Ok(None);
        }
        let low = match self.read_fraction(reader, low, sort)? {
            Ok(low) => low,
            Err(unread) => return Ok(Some(Err(unread))),
        };
        let mut high = match self.read_fraction(reader, high, sort)? {
            Ok(high) => high,
            Err(unread) => return Ok(Some(Err(unread))),
        };
        add(&mut high, low, &Integer::from(-1));
        let form = reader.form(high);
        let rational = if strict {
            Said::Strict(vec![form])
        } else {
            Said::Facts(vec![form])
        };
        // What its definition says of the cross products, which the
        // statement of the order shows to say the same.
        let crossed = match self.opened_value(Value::neutral(neutral))? {
            Some(next) => {
                let next = self.machine.force(self.writer, next)?;
                self.nested(|check| check.proposition(reader, next))?
            }
            None => Ok(Said::Nothing),
        };
        Ok(Some(Ok(match crossed {
            Ok(crossed) => Said::Same(vec![rational, facts_of(crossed)]),
            Err(Unread) => rational,
        })))
    }

    /// A value of a fraction type as a polynomial over unknowns of the
    /// rational sort: a function of it by its rule, where the ratio of
    /// `fraction` is read; a value written with a constructor whose top
    /// and bottom compute to closed numbers, their ratio, a new unknown
    /// `c` with `bottom · c = top`; and an atom otherwise, above zero
    /// where every top is.
    pub(super) fn read_fraction(
        &mut self,
        reader: &mut Reader,
        value: Value,
        sort: u32,
    ) -> Result<Result<Polynomial, Unread>, Wrong> {
        self.machine.step()?;
        let fraction = reader.fractions[sort as usize];
        let met = self.machine.force(self.writer, value)?;
        if self.machine.flexible(met).is_some() {
            return Ok(Err(Unread));
        }
        if let Some(neutral) = met.as_it_stands().neutral()
            && let Some((global, operands)) = self.defined_call(reader, neutral)?
            && let Some(Known::Operation {
                operation: function,
                of,
            }) = self.known_name(global)
            && let of = self.companion(global, of)?
            && self.machine.same_global(of, fraction.fraction)
            && arity(function, fraction.signed) == Some(operands.len())
            // A negation keeps the bottom, and reads no ratio `fraction`
            // keeps; every other function does.
            && (fraction.functions
                || (function == Operation::Negation && fraction.bottom_positive))
            // A quotient and an inverse read the top of the divisor above
            // zero, but a quotient that is given its divisor is not zero;
            // an inverse of a type with a sign is read inside such a
            // quotient alone.
            && match function {
                // Conversion reads no quotient and no inverse: each is a
                // new unknown with what it states.
                Operation::Quotient | Operation::Inverse if reader.extent != Extent::Whole => false,
                Operation::Quotient => fraction.top_positive || fraction.signed,
                Operation::Inverse => fraction.top_positive,
                Operation::Sum | Operation::Difference | Operation::SignedDifference { .. } | Operation::Negation | Operation::Product { .. } | Operation::Half | Operation::Remainder | Operation::FlooredQuotient | Operation::Modulo | Operation::Minimum | Operation::Maximum | Operation::PowerOfTwo { .. } | Operation::QuotientCount | Operation::RemainderCount | Operation::LessOrEqual { .. } | Operation::Less => true,
            }
        {
            if reader.extent != Extent::Whole
                && matches!(function, Operation::Product { .. })
                && !self.closed_factor(reader, &operands, Sort::Fraction(sort))?
            {
                return self.fraction_atom(reader, met, sort);
            }
            let mut read = Vec::with_capacity(operands.len());
            // The proof a quotient is given is no number.
            let numbers = operands.len().min(2);
            for operand in operands.into_iter().take(numbers) {
                match self.nested(|check| check.read_fraction(reader, operand, sort))? {
                    Ok(polynomial) => read.push(polynomial),
                    Err(unread) => return Ok(Err(unread)),
                }
            }
            return Ok(Ok(match function {
                Operation::Sum => {
                    let mut sum = read[0].clone();
                    add(&mut sum, read[1].clone(), &Integer::ONE);
                    sum
                }
                Operation::Product { .. } if reader.extent != Extent::Whole => {
                    match product_by_closed(&read[0], &read[1]) {
                        Some(product) => product,
                        None => return self.fraction_atom(reader, met, sort),
                    }
                }
                Operation::Product { .. } => multiplied(&read[0], &read[1]),
                Operation::Inverse => {
                    let one = constant(Integer::ONE);
                    inverse_of(reader, &one, &read[0], true)
                }
                // Given its divisor is not zero: `q` with `q · y = x`.
                Operation::Quotient if fraction.signed => {
                    inverse_of(reader, &read[0], &read[1], false)
                }
                Operation::Quotient => inverse_of(reader, &read[0], &read[1], true),
                Operation::Negation => {
                    let mut negation = constant(Integer::ZERO);
                    add(&mut negation, read[0].clone(), &Integer::from(-1));
                    negation
                }
                Operation::Difference => {
                    let mut difference = read[0].clone();
                    add(&mut difference, read[1].clone(), &Integer::from(-1));
                    difference
                }
                Operation::Half => multiplied(
                    &read[0],
                    &ratio(Rational::new(Integer::ONE, Integer::from(2))),
                ),
                // `arity` reads no other.
                Operation::SignedDifference { .. }
                | Operation::Remainder
                | Operation::FlooredQuotient
                | Operation::Modulo
                | Operation::Minimum
                | Operation::Maximum
                | Operation::PowerOfTwo { .. }
                | Operation::QuotientCount
                | Operation::RemainderCount
                | Operation::LessOrEqual { .. }
                | Operation::Less => return Ok(Err(Unread)),
            }));
        }
        // A value written with a constructor, of a closed ratio.
        let weak = self.weak_head(met)?;

        if fraction.bottom_positive
            && weak
                .as_it_stands()
                .constructor_applied(self.machine.region())
                .is_some()
        {
            let number = if fraction.signed {
                Sort::Integer
            } else {
                Sort::Natural
            };
            let top = self.member_called(fraction.top, &[weak])?;
            let bottom = self.member_called(fraction.bottom, &[weak])?;
            // A closed ratio: the top and the bottom computed to numbers.
            let top_closed = self.nested(|check| check.closed_integer(top))?;
            let bottom_closed = self.nested(|check| check.closed_integer(bottom))?;
            if let (Some((negative, top)), Some((false, bottom))) = (top_closed, bottom_closed)
                && !bottom.is_empty()
            {
                let mut top = Integer::from_natural(&top);
                if negative {
                    top = top.negated();
                }
                let bottom = Integer::from_natural(&bottom);
                return Ok(Ok(ratio(Rational::new(top, bottom))));
            }
            let top = self.nested(|check| check.read_number(reader, top, number))?;
            let bottom = self.nested(|check| check.read_number(reader, bottom, Sort::Natural))?;
            if let (Ok(top), Ok(bottom)) = (top, bottom)
                && let Some(field) = self.fraction_field(reader, weak, fraction, &top, &bottom)?
            {
                return Ok(Ok(field));
            }
        }
        self.fraction_atom(reader, met, sort)
    }

    /// A value of a fraction type as an atom: the value as it was met,
    /// above zero where every top is.
    fn fraction_atom(
        &mut self,
        reader: &mut Reader,
        met: Value,
        sort: u32,
    ) -> Result<Result<Polynomial, Unread>, Wrong> {
        let fraction = reader.fractions[sort as usize];
        let shape = self
            .machine
            .shape_number(self.writer, &mut reader.atom_shapes, met)?;
        if reader.identifies
            && let Some(unknown) =
                self.found_by_shape(&reader.atoms_met, (shape, Sort::Fraction(sort)), met)?
        {
            return Ok(Ok(single(unknown)));
        }
        let key = match reader.extent {
            Extent::Whole => Some(self.atom_key(&mut reader.keys, met)?),
            Extent::Linear { .. } => None,
        };
        let candidates = if reader.identifies {
            reader.candidates(key, Sort::Fraction(sort))
        } else {
            Vec::new()
        };
        for place in candidates {
            let (atom, _, unknown, _) = reader.atoms[place];
            match self.atoms_one(reader.extent, atom, met)? {
                Atoms::One => {
                    reader
                        .atoms_met
                        .push((shape, Sort::Fraction(sort)), met, unknown);
                    return Ok(Ok(single(unknown)));
                }
                Atoms::Waits => return Ok(Err(Unread)),
                Atoms::Two => {}
            }
        }
        let unknown = reader.new_rational(StandsFor::Fraction(met));
        reader.push_atom((met, Sort::Fraction(sort), unknown, met), key);
        reader
            .atoms_met
            .push((shape, Sort::Fraction(sort)), met, unknown);
        if fraction.top_positive {
            reader.positive.push(unknown);
            let source = std::mem::replace(&mut reader.source, Source::Made);
            reader.strict_fact(Form::of(Integer::ZERO, vec![(unknown, Integer::ONE)]));
            reader.source = source;
        }
        Ok(Ok(single(unknown)))
    }

    /// A value written with a constructor whose top and bottom computed
    /// to those of a field of another fraction type, or to their
    /// negation and those: the value is that field's, or its negation, as
    /// `.Positive(p)` and `.Negative(p)` of a rational are the part `p`.
    /// None where no field is so. O(the fields, each read once).
    fn fraction_field(
        &mut self,
        reader: &mut Reader,
        value: Value,
        fraction: FractionSort,
        top: &Polynomial,
        bottom: &Polynomial,
    ) -> Result<Option<Polynomial>, Wrong> {
        let Some(written) = self.machine.constructor_of(self.writer, value)? else {
            return Ok(None);
        };
        let former = self.machine.bare(fraction.former)?;
        let former = self.machine.region()[former];
        let (Some(mut telescope), _) = self.fields_of(former, written.mention())? else {
            return Ok(None);
        };
        let given = written.fields();
        let (top, bottom) = (reader.form(top.clone()), reader.form(bottom.clone()));
        for position in 0..given.count() {
            let field_type = self.parameter(&telescope)?;
            let field = self
                .machine
                .region()
                .argument(given, position)
                .ok_or(Wrong::malformed())?;
            if self.give(&mut telescope, field).is_err() {
                return Ok(None);
            }
            let Some(other) = self.fraction_sort(reader, field_type)? else {
                continue;
            };
            let other_sort = reader.fractions[other as usize];
            if self.machine.same_global(other_sort.former, fraction.former)
                || !other_sort.bottom_positive
            {
                continue;
            }
            let number = if other_sort.signed {
                Sort::Integer
            } else {
                Sort::Natural
            };
            let field_top = self.member_called(other_sort.top, &[field])?;
            let field_bottom = self.member_called(other_sort.bottom, &[field])?;
            let (Ok(field_top), Ok(field_bottom)) = (
                self.nested(|check| check.read_number(reader, field_top, number))?,
                self.nested(|check| check.read_number(reader, field_bottom, Sort::Natural))?,
            ) else {
                continue;
            };
            let (field_top, field_bottom) = (reader.form(field_top), reader.form(field_bottom));
            if field_bottom != bottom {
                continue;
            }
            let negated = if field_top == top {
                false
            } else if field_top.negated() == top {
                true
            } else {
                continue;
            };
            let Ok(mut read) = self.nested(|check| check.read_fraction(reader, field, other))?
            else {
                return Ok(None);
            };
            if negated {
                let mut negation = constant(Integer::ZERO);
                add(&mut negation, read, &Integer::from(-1));
                read = negation;
            }
            return Ok(Some(read));
        }
        Ok(None)
    }
}

/// `x / y` where `y` is not zero: by a number its inverse times `x`, and
/// otherwise a new unknown `d` with `d · y = x`, above zero where
/// `positive`. Two quotients of the same polynomials are one unknown:
/// each is keyed by the forms of its operands and what each was
/// multiplied by to be whole, so the key is exact.
fn inverse_of(
    reader: &mut Reader,
    dividend: &Polynomial,
    divisor: &Polynomial,
    positive: bool,
) -> Polynomial {
    if let Some(by) = constant_of(divisor)
        && !by.is_zero()
    {
        return multiplied(dividend, &ratio(Rational::whole(Integer::ONE).divided(&by)));
    }
    let (top, top_scale) = reader.scaled_form(dividend.clone());
    let (bottom, bottom_scale) = reader.scaled_form(divisor.clone());
    let key = (
        EXACT_QUOTIENT,
        vec![
            top,
            bottom,
            Form::constant(top_scale),
            Form::constant(bottom_scale),
        ],
    );
    let quotient = match reader.made.get(&key) {
        Some(quotient) => *quotient,
        None => {
            let quotient = reader.new_rational(StandsFor::Made);
            reader.made.insert(key, quotient);
            let mut scaled = multiplied(&single(quotient), divisor);
            add(&mut scaled, dividend.clone(), &Integer::from(-1));
            let form = reader.form(scaled);
            let source = std::mem::replace(&mut reader.source, Source::Made);
            reader.fact(form.negated());
            reader.fact(form);
            reader.source = source;
            quotient
        }
    };
    if positive && !reader.positive.contains(&quotient) {
        let source = std::mem::replace(&mut reader.source, Source::Made);
        reader.positive.push(quotient);
        reader.strict_fact(Form::of(Integer::ZERO, vec![(quotient, Integer::ONE)]));
        reader.source = source;
    }
    single(quotient)
}
