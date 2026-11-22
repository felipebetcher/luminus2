//! A fraction type read by decided arithmetic (`language/proofs.md`,
//! Decided arithmetic, Terms; `language/memory.md`, Parts, Rationals): a
//! type the block states it reads as a fraction (`Known::Fraction`) is
//! read at the rational sort, the value of `x` being `top(x) /
//! bottom(x)`.
//!
//! What is read rests on the laws the block states it reads of the type
//! (`luminus_terms`, `FractionLaw`), each checked where it is declared
//! (`stated_law`), so a law not stated reads less:
//!
//! - with the bottoms above zero, an order of the type is the fact of the
//!   difference, strict for `<`, and also what its definition says of the
//!   cross products, since the two say the same (`Said::Same`); a
//!   negation of the type is the negation of its operand;
//! - with every top above zero too, each atom is an unknown above zero,
//!   and so is a product of those;
//! - with the ratio `fraction` keeps, a function of the type is its rule
//!   over its operands: the half `x · 1/2`, a quotient by a closed number
//!   the dividend times its inverse, by another value a new unknown `d`
//!   with `d · y = x`, above zero where every top is (of a type with a
//!   sign, the call is given that its divisor is not zero), and an
//!   inverse a new unknown above zero with `d · x = 1`;
//! - with one spelling, an `Equal` of two values is read as a goal too.
//!
//! A value written with a constructor whose top and bottom compute to
//! closed numbers is their ratio; one whose top and bottom are those of a
//! field of another fraction type, or their negation, is that field, as
//! `.Negative(p)` of a rational is `-p`.
//!
//! Time: O(the heads read), as the rest of the reading; a constructor
//! O(its fields), each read once. Space: the fraction types met.

use luminus_structures::{Integer, Rational};
use luminus_terms::arithmetic::Form;
use luminus_terms::{FractionLaw, FractionLawKind, Known, Operation, Stating};

use super::{
    EXACT_QUOTIENT, Hole, Polynomial, Said, Sort, add, constant, facts_of, multiplied, single,
};
use crate::convert::{Comparison, Converting, Levels};
use crate::evaluate::Reader;
use crate::values::{Environment, Global, Instance, Node, Value};
use crate::waiting::RunFromPlain;
use crate::waiting::Work;
use crate::world::Wrong;

/// A fraction type a reading met, and the laws the block in work states
/// it reads of it.
#[derive(Clone, Copy, Debug)]
pub(super) struct FractionSort {
    former: Global,
    /// Its member stated `Fraction`, which its laws, functions and
    /// orders name.
    fraction: Global,
    top: (Global, Instance),
    bottom: (Global, Instance),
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

impl FractionSort {
    /// The sort its tops are read at.
    fn number(self) -> Sort {
        if self.signed {
            Sort::Integer
        } else {
            Sort::Natural
        }
    }
}

impl Hole<'_, '_> {
    /// The fraction type of a former, as a sort of the reading: met once,
    /// with the laws the block in work states it reads of it. None for
    /// another former. O(the fraction types met).
    pub(super) fn fraction_sort(
        &mut self,
        _work: &mut Work<'_>,
        former: Global,
    ) -> Result<Option<u32>, Wrong> {
        if let Some(place) = self.fractions.iter().position(|met| met.former == former) {
            return Ok(Some(place as u32));
        }
        let reader = self.reader;
        let Ok(rules) = reader.world.rules.as_ref() else {
            return Ok(None);
        };
        let Some((fraction, instance)) = rules.stated(Stating::Fraction, Some(former)) else {
            return Ok(None);
        };
        let Some(Known::Fraction {
            top,
            bottom,
            signed,
            ..
        }) = reader.known(fraction)
        else {
            return Ok(None);
        };
        let top = reader.global(fraction.source, instance, top, None);
        let bottom = reader.global(fraction.source, instance, bottom, None);
        let law = |kind| {
            rules
                .stated(Stating::FractionLaw(kind), Some(fraction))
                .and_then(|(law, _)| match reader.known(law) {
                    Some(Known::FractionLaw { law, .. }) => Some(law),
                    _ => None,
                })
        };
        let bottom_positive = law(FractionLawKind::BottomPositive).is_some();
        let top_positive = bottom_positive && law(FractionLawKind::TopPositive).is_some();
        let functions = bottom_positive
            && match law(FractionLawKind::KeepsRatio) {
                Some(FractionLaw::KeepsRatio { above }) => !above || top_positive,
                _ => false,
            };
        let one_spelling = bottom_positive && law(FractionLawKind::OneSpelling).is_some();
        self.fractions.push(FractionSort {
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
        Ok(Some((self.fractions.len() - 1) as u32))
    }

    /// An order of a fraction type at two values, where its bottoms are
    /// above zero: the difference of the two, at least or above zero, and
    /// what its definition says of the cross products. None where it is
    /// no such order, which is opened.
    pub(super) fn fraction_order(
        &mut self,
        work: &mut Work<'_>,
        value: Value,
    ) -> Result<Option<Said>, Wrong> {
        let Some((operation, of, operands)) = self.reader.operation_of(value) else {
            return Ok(None);
        };
        let strict = match operation {
            Operation::Less => true,
            Operation::LessOrEqual { .. } => false,
            _ => return Ok(None),
        };
        let [low, high] = operands[..] else {
            return Ok(None);
        };
        let Some(Known::Fraction { of: former, .. }) = self.reader.known(of) else {
            return Ok(None);
        };
        let (former, _) = self.reader.global(of.source, Instance::OWN, former, None);
        let Some(sort) = self.fraction_sort(work, former)? else {
            return Ok(None);
        };
        let fraction = self.fractions[sort as usize];
        if fraction.fraction != of || !fraction.bottom_positive {
            return Ok(None);
        }
        let low = self.read_number(work, low, Sort::Fraction(sort))?;
        let mut high = self.read_number(work, high, Sort::Fraction(sort))?;
        add(&mut high, low, &Integer::from(-1));
        let form = self.form(high);
        let rational = if strict {
            Said::Strict(vec![form])
        } else {
            Said::Facts(vec![form])
        };
        let crossed = match self.reader.open(value).driven(work)? {
            Some(next) => work.nested(|work| self.proposition(work, next))?,
            None => Said::Nothing,
        };
        Ok(Some(Said::Same(vec![rational, facts_of(crossed)])))
    }

    /// A value of a fraction type as a polynomial over unknowns of the
    /// rational sort: a function of it by its rule, where the laws let it
    /// be read so; a value written with a constructor, by its top and
    /// bottom; and an atom otherwise.
    pub(super) fn read_fraction(
        &mut self,
        work: &mut Work<'_>,
        met: Value,
        sort: u32,
    ) -> Result<Polynomial, Wrong> {
        work.step()?;
        let fraction = self.fractions[sort as usize];
        if let Some((function, of, operands)) = self.reader.operation_of(met)
            && of == fraction.fraction
            && arity(function, fraction.signed) == Some(operands.len())
            // A negation keeps the bottom, and reads no ratio `fraction`
            // keeps; every other function does.
            && (fraction.functions
                || (function == Operation::Negation && fraction.bottom_positive))
            // A quotient and an inverse read the top of the divisor above
            // zero, but a quotient that is given its divisor is not zero.
            && match function {
                Operation::Quotient => fraction.top_positive || fraction.signed,
                Operation::Inverse => fraction.top_positive,
                _ => true,
            }
        {
            let mut read = Vec::with_capacity(2);
            // The proof a quotient or a difference is given is no number.
            for operand in operands.into_iter().take(2) {
                read.push(self.read_number(work, operand, Sort::Fraction(sort))?);
            }
            let mut read = read.into_iter();
            let mut next = || read.next().unwrap_or_default();
            return Ok(match function {
                Operation::Sum => {
                    let mut sum = next();
                    add(&mut sum, next(), &Integer::ONE);
                    sum
                }
                Operation::Product { .. } => {
                    let left = next();
                    multiplied(&left, &next())
                }
                Operation::Inverse => {
                    let operand = next();
                    self.inverse_of(&constant(Integer::ONE), &operand, true)
                }
                // Given its divisor is not zero: `q` with `q · y = x`.
                Operation::Quotient => {
                    let (dividend, divisor) = (next(), next());
                    self.inverse_of(&dividend, &divisor, !fraction.signed)
                }
                Operation::Negation => {
                    let mut negation = Polynomial::default();
                    add(&mut negation, next(), &Integer::from(-1));
                    negation
                }
                Operation::Difference => {
                    let mut difference = next();
                    add(&mut difference, next(), &Integer::from(-1));
                    difference
                }
                _ => multiplied(
                    &next(),
                    &ratio(Rational::new(Integer::ONE, Integer::from(2))),
                ),
            });
        }
        // A value written with a constructor, by its top and bottom.
        let weak = self.reader.weak_head(met).driven(work)?;
        if fraction.bottom_positive && self.is_constructor(weak) {
            let top = member_called(self.reader, work, fraction.top, weak)?;
            let bottom = member_called(self.reader, work, fraction.bottom, weak)?;
            let top_closed = work.nested(|work| self.reader.closed_number(work, top))?;
            let bottom_closed = work.nested(|work| self.reader.closed_number(work, bottom))?;
            if let (Some(top), Some(bottom)) = (top_closed, bottom_closed)
                && top.is_whole()
                && bottom.is_whole()
                && !bottom.is_negative()
                && !bottom.is_zero()
            {
                return Ok(ratio(top.divided(&bottom)));
            }
            let top = self.read_number(work, top, fraction.number())?;
            let bottom = self.read_number(work, bottom, Sort::Natural)?;
            if let Some(field) = self.fraction_field(work, weak, fraction, top, bottom)? {
                return Ok(field);
            }
        }
        self.fraction_atom(work, met, sort)
    }

    /// Whether a value at its weak head is a constructor applied.
    fn is_constructor(&self, value: Value) -> bool {
        match self.store().node(value) {
            Node::Rigid { global, .. } => matches!(
                self.reader.declaration(global),
                Some(luminus_terms::Declaration::Constructor { .. })
            ),
            _ => false,
        }
    }

    /// A value of a fraction type as an atom: the value as it was met,
    /// one unknown with each atom of the type it converts with, and above
    /// zero where every top is.
    fn fraction_atom(
        &mut self,
        work: &mut Work<'_>,
        met: Value,
        sort: u32,
    ) -> Result<Polynomial, Wrong> {
        let mut converting = Converting::new(self.reader, Levels::Aside);
        for &(atom, of, unknown) in &self.atoms {
            if of == Sort::Fraction(sort)
                && converting.compare(work, self.depth, atom, met, Comparison::Same)?
            {
                return Ok(single(unknown));
            }
        }
        let unknown = self.new_rational();
        self.atoms.push((met, Sort::Fraction(sort), unknown));
        if self.fractions[sort as usize].top_positive {
            self.positive_made(unknown);
        }
        Ok(single(unknown))
    }

    /// A value written with a constructor whose top and bottom read as
    /// those of a field of another fraction type, or as their negation
    /// and those: the value is that field's, or its negation. None where
    /// no field is so. O(the fields, each read once).
    fn fraction_field(
        &mut self,
        work: &mut Work<'_>,
        value: Value,
        fraction: FractionSort,
        top: Polynomial,
        bottom: Polynomial,
    ) -> Result<Option<Polynomial>, Wrong> {
        let reader = self.reader;
        let Some((constructor, instance, arguments)) = reader.rigid_parts(value) else {
            return Ok(None);
        };
        let Some(declaration) = reader.declaration(constructor) else {
            return Ok(None);
        };
        let parameters = reader.parameters_of_constructor(constructor)? as usize;
        let declared = reader
            .evaluate(
                constructor.source,
                instance,
                Environment::EMPTY,
                declaration.type_(),
            )
            .driven(work)?;
        let Node::FunctionType { closure, .. } = self.store().node(declared) else {
            return Ok(None);
        };
        let (top, bottom) = (self.form(top), self.form(bottom));
        let count = reader.binders(closure).min(arguments.len());
        let mut values: Vec<Value> = arguments.iter().take(parameters).copied().collect();
        for &field in arguments.iter().take(count).skip(parameters) {
            let field_type = reader.binder_type(closure, &values).driven(work)?;
            values.push(field);
            let field_type = reader.weak_head(field_type).driven(work)?;
            let Node::Rigid { global, .. } = self.store().node(field_type) else {
                continue;
            };
            let Some(other) = self.fraction_sort(work, global)? else {
                continue;
            };
            let other_sort = self.fractions[other as usize];
            if other_sort.former == fraction.former || !other_sort.bottom_positive {
                continue;
            }
            let field_top = member_called(reader, work, other_sort.top, field)?;
            let field_bottom = member_called(reader, work, other_sort.bottom, field)?;
            let field_top = self.read_number(work, field_top, other_sort.number())?;
            let field_bottom = self.read_number(work, field_bottom, Sort::Natural)?;
            let (field_top, field_bottom) = (self.form(field_top), self.form(field_bottom));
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
            let mut read = self.read_number(work, field, Sort::Fraction(other))?;
            if negated {
                let mut negation = Polynomial::default();
                add(&mut negation, read, &Integer::from(-1));
                read = negation;
            }
            return Ok(Some(read));
        }
        Ok(None)
    }

    /// `dividend / divisor` of the rational sort: by a closed number not
    /// zero, the product by its inverse; otherwise a new unknown `q` with
    /// `q · divisor = dividend`, made once for the same operands, and
    /// above zero where `positive`.
    fn inverse_of(
        &mut self,
        dividend: &Polynomial,
        divisor: &Polynomial,
        positive: bool,
    ) -> Polynomial {
        if let Some(by) = constant_of(divisor)
            && !by.is_zero()
        {
            return multiplied(dividend, &ratio(Rational::whole(Integer::ONE).divided(&by)));
        }
        let (top, top_scale) = self.scaled_form(dividend.clone());
        let (bottom, bottom_scale) = self.scaled_form(divisor.clone());
        let key = (
            EXACT_QUOTIENT,
            vec![
                top,
                bottom,
                Form::constant(top_scale),
                Form::constant(bottom_scale),
            ],
        );
        let quotient = match self.made.get(&key) {
            Some(quotient) => *quotient,
            None => {
                let quotient = self.new_rational();
                self.made.insert(key, quotient);
                let mut scaled = multiplied(&single(quotient), divisor);
                add(&mut scaled, dividend.clone(), &Integer::from(-1));
                let form = self.form(scaled);
                self.say_made(Said::Facts(vec![form.negated(), form]));
                quotient
            }
        };
        if positive && !self.positive.contains(&quotient) {
            self.positive_made(quotient);
        }
        single(quotient)
    }
}

/// Whether the member `law` states the law `stated` of the fraction
/// type of the member `fraction`, read by the reading itself: at new
/// variables for its binders, each binder that is a fact and its result
/// say what the law says of the top, the bottom and the fraction
/// (`luminus_terms`, `FractionLaw`). O(one reading of its type).
///
/// # Errors
///
/// At the bound of the work.
pub(crate) fn stated_law(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    law: Global,
    stated: FractionLaw,
    fraction: Global,
) -> Result<bool, Wrong> {
    let Some(Known::Fraction {
        of,
        top,
        bottom,
        signed,
    }) = reader.known(fraction)
    else {
        return Ok(false);
    };
    let companion = |target| reader.global(fraction.source, Instance::OWN, target, None);
    let (former, top, bottom) = (companion(of), companion(top), companion(bottom));
    let number = if signed { Sort::Integer } else { Sort::Natural };
    let of_type = reader.mention(former.0, former.1)?;
    let type_ = reader.declared_type(work, law, Instance::OWN)?;
    let Node::FunctionType { closure, .. } =
        reader.store().node(reader.weak_head(type_).driven(work)?)
    else {
        return Ok(false);
    };
    let mut hole = Hole::new(reader, reader.depth, luminus_structures::Map::default());
    let (types, values) = hole.opened(work, closure)?;
    let result = reader.result(closure, &values).driven(work)?;
    let mut converting = Converting::new(reader, Levels::Aside);
    let mut same = |work: &mut Work<'_>, depth, left, right| {
        converting.compare(work, depth, left, right, Comparison::Same)
    };
    // What a binder or the result says, as facts.
    let says = |hole: &mut Hole<'_, '_>, work: &mut Work<'_>, value| -> Result<_, Wrong> {
        Ok(match facts_of(hole.proposition(work, value)?) {
            Said::Facts(forms) => Some(forms),
            _ => None,
        })
    };
    // The polynomial of a member at a value, at a sort.
    let read = |hole: &mut Hole<'_, '_>, work: &mut Work<'_>, member, at, sort| {
        let value = member_called(reader, work, member, at)?;
        hole.read_number(work, value, sort)
    };
    // `p - 1 >= 0`.
    let positive = |hole: &mut Hole<'_, '_>, polynomial: &Polynomial| {
        let mut fact = polynomial.clone();
        add(&mut fact, constant(Integer::ONE), &Integer::from(-1));
        hole.form(fact)
    };
    // `left - right` and its negation, as an `Equal` says.
    let equal = |hole: &mut Hole<'_, '_>, mut left: Polynomial, right: Polynomial| {
        add(&mut left, right, &Integer::from(-1));
        let form = hole.form(left);
        vec![form.negated(), form]
    };
    Ok(match stated {
        FractionLaw::BottomPositive | FractionLaw::TopPositive => {
            let ([x_type], [x]) = (types.as_slice(), values.as_slice()) else {
                return Ok(false);
            };
            let (member, sort) = if stated == FractionLaw::TopPositive {
                (top, number)
            } else {
                (bottom, Sort::Natural)
            };
            if !same(work, hole.depth, *x_type, of_type)? {
                return Ok(false);
            }
            let read = read(&mut hole, work, member, *x, sort)?;
            let expected = positive(&mut hole, &read);
            says(&mut hole, work, result)? == Some(vec![expected])
        }
        FractionLaw::KeepsRatio { above } => {
            if values.len() != 3 + usize::from(above) {
                return Ok(false);
            }
            let (t, b) = (values[0], values[1]);
            let t_read = hole.read_number(work, t, number)?;
            let b_read = hole.read_number(work, b, Sort::Natural)?;
            let mut facts = Vec::new();
            if above {
                facts.push((types[2], positive(&mut hole, &t_read)));
            }
            facts.push((types[types.len() - 1], positive(&mut hole, &b_read)));
            for (binder, expected) in facts {
                if says(&mut hole, work, binder)? != Some(vec![expected]) {
                    return Ok(false);
                }
            }
            let function = reader.mention(fraction, Instance::OWN)?;
            let made = reader.apply_slice(function, &[t, b]).driven(work)?;
            let top_made = read(&mut hole, work, top, made, number)?;
            let bottom_made = read(&mut hole, work, bottom, made, Sort::Natural)?;
            let expected = equal(
                &mut hole,
                multiplied(&top_made, &b_read),
                multiplied(&t_read, &bottom_made),
            );
            says(&mut hole, work, result)? == Some(expected)
        }
        FractionLaw::OneSpelling => {
            let ([a_type, b_type, cross], [a, b, _]) = (types.as_slice(), values.as_slice()) else {
                return Ok(false);
            };
            let depth = hole.depth;
            if !(same(work, depth, *a_type, of_type)? && same(work, depth, *b_type, of_type)?) {
                return Ok(false);
            }
            let top_a = read(&mut hole, work, top, *a, number)?;
            let bottom_b = read(&mut hole, work, bottom, *b, Sort::Natural)?;
            let top_b = read(&mut hole, work, top, *b, number)?;
            let bottom_a = read(&mut hole, work, bottom, *a, Sort::Natural)?;
            let expected = equal(
                &mut hole,
                multiplied(&top_a, &bottom_b),
                multiplied(&top_b, &bottom_a),
            );
            if says(&mut hole, work, *cross)? != Some(expected) {
                return Ok(false);
            }
            let result = reader.weak_head(result).driven(work)?;
            let Node::Rigid {
                global, arguments, ..
            } = reader.store().node(result)
            else {
                return Ok(false);
            };
            let [equal_of, left, right] = *reader.store().list(arguments) else {
                return Ok(false);
            };
            matches!(reader.known(global), Some(Known::Equal { .. }))
                && same(work, depth, equal_of, of_type)?
                && same(work, depth, left, *a)?
                && same(work, depth, right, *b)?
        }
    })
}

/// A rational constant.
fn ratio(value: Rational) -> Polynomial {
    let mut polynomial = Polynomial::default();
    if !value.is_zero() {
        polynomial.insert(Vec::new(), value);
    }
    polynomial
}

/// The constant a polynomial is, where it is one.
fn constant_of(polynomial: &Polynomial) -> Option<Rational> {
    match polynomial.len() {
        0 => Some(Rational::ZERO),
        1 => polynomial.get(&Vec::new()).cloned(),
        _ => None,
    }
}

/// A member called at one value.
fn member_called(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    (member, instance): (Global, Instance),
    value: Value,
) -> Result<Value, Wrong> {
    let function = reader.mention(member, instance)?;
    reader.apply_slice(function, &[value]).driven(work)
}

/// How many operands a function of a fraction type takes: a quotient of a
/// type with a sign takes the proof that its divisor is not zero too, and
/// a difference of a type with no sign the proof that its second value is
/// below its first. None for an operation no fraction type has.
fn arity(function: Operation, signed: bool) -> Option<usize> {
    Some(match function {
        Operation::Half | Operation::Negation | Operation::Inverse => 1,
        Operation::Quotient if signed => 3,
        Operation::Difference if !signed => 3,
        Operation::Sum
        | Operation::Product { .. }
        | Operation::Quotient
        | Operation::Difference => 2,
        _ => return None,
    })
}

/// One proposition read two ways as the last of them, what its definition
/// says; any other as it is.
pub(super) fn crossed(said: Said) -> Said {
    match said {
        Said::Same(mut each) => each.pop().unwrap_or(Said::Nothing),
        other => other,
    }
}
