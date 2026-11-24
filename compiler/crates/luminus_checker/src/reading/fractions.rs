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

use luminus_rules::{FrozenArray, FrozenMap, InRun, waits};

use super::{
    EXACT_QUOTIENT, Hole, Polynomial, Said, Sort, State, add, constant, facts_of, multiplied,
    single,
};
use crate::convert::Comparison;
use crate::evaluate::Reader;
use crate::values::{Environment, Global, Instance, Node, Value};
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

impl State<'_> {
    /// The fraction type of a former, as a sort of the reading: met once,
    /// with the laws the block in work states it reads of it. None for
    /// another former. O(the fraction types met).
    pub(super) fn fraction_sort<R: Copy>(
        &mut self,
        reader: Reader<'_, '_, R>,
        former: Global,
    ) -> Option<u32> {
        if let Some(place) = self.fractions.iter().position(|met| met.former == former) {
            return Some(place as u32);
        }
        let (fraction, instance) = reader.world.stated(Stating::Fraction, Some(former))?;
        let Some(Known::Fraction {
            top,
            bottom,
            signed,
            ..
        }) = reader.known(fraction)
        else {
            return None;
        };
        let top = reader.global(fraction.source, instance, top, None);
        let bottom = reader.global(fraction.source, instance, bottom, None);
        let law = |kind| {
            reader
                .world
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
        self.fractions = self.fractions.push(
            self.region,
            FractionSort {
                former,
                fraction,
                top,
                bottom,
                signed,
                bottom_positive,
                top_positive,
                functions,
                one_spelling,
            },
        );
        Some((self.fractions.len() - 1) as u32)
    }

    /// A function of a fraction type of the sort `sort` by its rule, of
    /// the polynomials of its operands.
    fn fraction_function(
        &mut self,
        function: Operation,
        fraction: FractionSort,
        operands: Vec<Polynomial>,
    ) -> Polynomial {
        let mut read = operands.into_iter();
        let mut next = || read.next().unwrap_or_default();
        match function {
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
        }
    }
}

impl<'w, 'b> Hole<'w, 'b> {
    /// An order of a fraction type at two values, where its bottoms are
    /// above zero: the difference of the two, at least or above zero, and
    /// what its definition says of the cross products. None where it is
    /// no such order, which is opened.
    #[waits]
    pub(super) fn fraction_order(
        self,
        state: State<'w>,
        value: Value,
    ) -> Result<(State<'w>, Option<Said>), Wrong> {
        let mut state = state;
        let reader = self.reader;
        let Some((operation, of, operands)) =
            reader
                .operation_of(value)
                .await?
                .map(|(operation, of, operands)| {
                    (operation, of, <[Value; 2]>::try_from(operands).ok())
                })
        else {
            return Ok((state, None));
        };
        let strict = match operation {
            Operation::Less => true,
            Operation::LessOrEqual { .. } => false,
            _ => return Ok((state, None)),
        };
        let Some([low, high]) = operands else {
            return Ok((state, None));
        };
        let Some(Known::Fraction { of: former, .. }) = reader.known(of) else {
            return Ok((state, None));
        };
        let (former, _) = reader.global(of.source, Instance::OWN, former, None);
        let Some(sort) = state.fraction_sort(reader, former) else {
            return Ok((state, None));
        };
        let fraction = state.fraction(sort);
        if fraction.fraction != of || !fraction.bottom_positive {
            return Ok((state, None));
        }
        let (read, low) = self.read_number(state, low, Sort::Fraction(sort)).await?;
        let low = reader.own(low);
        let form = {
            let (read, mut high) = self.read_number(read, high, Sort::Fraction(sort)).await?;
            state = read;
            add(&mut high, low.clone(), &Integer::from(-1));
            state.form(high)
        };
        let rational = reader.own(if strict {
            Said::Strict(vec![form])
        } else {
            Said::Facts(vec![form])
        });
        let crossed = match reader.open(value).await? {
            Some(next) => {
                let (read, said) = self.proposition(state, next).await?;
                state = read;
                said
            }
            None => Said::Nothing,
        };
        Ok((
            state,
            Some(Said::Same(vec![rational.clone(), facts_of(crossed)])),
        ))
    }

    /// A value of a fraction type as a polynomial over unknowns of the
    /// rational sort: a function of it by its rule, where the laws let it
    /// be read so; a value written with a constructor, by its top and
    /// bottom; and an atom otherwise.
    #[waits]
    pub(super) fn read_fraction(
        self,
        state: State<'w>,
        met: Value,
        sort: u32,
    ) -> Result<(State<'w>, Polynomial), Wrong> {
        let mut state = state;
        let reader = self.reader;
        let fraction = state.fraction(sort);
        let function = reader
            .operation_of(met)
            .await?
            .and_then(|(function, of, operands)| {
                (of == fraction.fraction
                && arity(function, fraction.signed) == Some(operands.len())
                // A negation keeps the bottom, and reads no ratio
                // `fraction` keeps; every other function does.
                && (fraction.functions
                    || (function == Operation::Negation && fraction.bottom_positive))
                // A quotient and an inverse read the top of the divisor
                // above zero, but a quotient that is given its divisor is
                // not zero.
                && match function {
                    Operation::Quotient => fraction.top_positive || fraction.signed,
                    Operation::Inverse => fraction.top_positive,
                    _ => true,
                })
                .then(|| (function, reader.freeze(&operands)))
            });
        if let Some((function, operands)) = function {
            // The proof a quotient or a difference is given is no number.
            let fractions = reader.freeze(&[Sort::Fraction(sort); 2][..operands.len().min(2)]);
            let (mut state, read) = self.read_numbers(state, operands, fractions).await?;
            let read = state.fraction_function(function, fraction, read);
            return Ok((state, read));
        }
        // A value written with a constructor, by its top and bottom.
        let weak = reader.weak_head(met).await?;
        if fraction.bottom_positive && self.is_constructor(weak.value()).await? {
            let top = member_called(reader, fraction.top, weak.value()).await?;
            let bottom = member_called(reader, fraction.bottom, weak.value()).await?;
            let top_closed = reader.own(reader.closed_number(top).await?);
            let bottom_closed = reader.closed_number(bottom).await?;
            match (top_closed, bottom_closed) {
                (Some(top), Some(bottom))
                    if top.is_whole()
                        && bottom.is_whole()
                        && !bottom.is_negative()
                        && !bottom.is_zero() =>
                {
                    return Ok((state, ratio(top.divided(&bottom))));
                }
                _ => {}
            }
            let (read, top) = self.read_number(state, top, fraction.number()).await?;
            let top = reader.own(top);
            let (read, bottom) = self.read_number(read, bottom, Sort::Natural).await?;
            let bottom = reader.own(bottom);
            let (read, field) = self
                .fraction_field(read, weak.value(), fraction, (top, bottom))
                .await?;
            state = read;
            if let Some(field) = field {
                return Ok((state, field));
            }
        }
        self.fraction_atom(state, met, sort).await
    }

    /// Whether a value at its weak head is a constructor applied.
    #[waits]
    fn is_constructor(self, value: Value) -> Result<bool, Wrong> {
        Ok(match self.store().node_as_it_stands(value) {
            Node::Rigid { global, .. } => matches!(
                self.reader.declaration(global).await?,
                Some((luminus_terms::Declaration::Constructor { .. }, _))
            ),
            _ => false,
        })
    }

    /// A value of a fraction type as an atom: the value as it was met,
    /// one unknown with each atom of the type it converts with, and above
    /// zero where every top is.
    #[waits]
    fn fraction_atom(
        self,
        state: State<'w>,
        met: Value,
        sort: u32,
    ) -> Result<(State<'w>, Polynomial), Wrong> {
        let mut state = state;
        for &(atom, of, unknown) in state.atoms.read() {
            if of == Sort::Fraction(sort)
                && self
                    .reader
                    .compare(state.depth, atom, met, Comparison::Same)
                    .await?
            {
                return Ok((state, single(unknown)));
            }
        }
        let unknown = state.new_rational();
        state.atoms = state
            .atoms
            .push(state.region, (met, Sort::Fraction(sort), unknown));
        if state.fraction(sort).top_positive {
            state.positive_made(unknown);
        }
        Ok((state, single(unknown)))
    }

    /// A value written with a constructor whose top and bottom read as
    /// those of a field of another fraction type, or as their negation
    /// and those: the value is that field's, or its negation. None where
    /// no field is so. O(the fields, each read once).
    #[waits]
    fn fraction_field(
        self,
        state: State<'w>,
        value: Value,
        fraction: FractionSort,
        (top, bottom): (&'w Polynomial, &'w Polynomial),
    ) -> Result<(State<'w>, Option<Polynomial>), Wrong> {
        let mut state = state;
        let reader = self.reader;
        let Some((constructor, instance, arguments)) =
            reader
                .rigid_parts(value)
                .map(|(constructor, instance, arguments)| {
                    (constructor, instance, reader.freeze(&arguments))
                })
        else {
            return Ok((state, None));
        };
        let Some((declaration, source)) = reader.declaration(constructor).await? else {
            return Ok((state, None));
        };
        let parameters = reader.parameters_of_constructor(constructor).await? as usize;
        let declared = reader
            .evaluate(source, instance, Environment::EMPTY, declaration.type_())
            .await?;
        let Node::FunctionType { closure, .. } = self.store().node_as_it_stands(declared) else {
            return Ok((state, None));
        };
        let forms = reader.own((state.form(top.clone()), state.form(bottom.clone())));
        let count = reader.binders(closure).min(arguments.len());
        // Each field is read under the arguments before it.
        for index in parameters..count {
            let field = arguments[index];
            let field_type = reader.binder_type(closure, &arguments[..index]).await?;
            let field_type = reader.weak_head(field_type).await?;
            let Node::Rigid { global, .. } = self.store().node(field_type) else {
                continue;
            };
            let Some(other) = state.fraction_sort(reader, global) else {
                continue;
            };
            let other_sort = state.fraction(other);
            if other_sort.former == fraction.former || !other_sort.bottom_positive {
                continue;
            }
            let field_top = member_called(reader, other_sort.top, field).await?;
            let field_bottom = member_called(reader, other_sort.bottom, field).await?;
            let (read, field_top) = self
                .read_number(state, field_top, other_sort.number())
                .await?;
            let field_top = reader.own(field_top);
            let (read, field_bottom) = self.read_number(read, field_bottom, Sort::Natural).await?;
            state = read;
            let negated = {
                let (field_top, field_bottom) =
                    (state.form(field_top.clone()), state.form(field_bottom));
                let (top, bottom) = forms;
                if field_bottom != *bottom {
                    None
                } else if field_top == *top {
                    Some(false)
                } else if field_top.negated() == *top {
                    Some(true)
                } else {
                    None
                }
            };
            let Some(negated) = negated else {
                continue;
            };
            let (state, mut read) = self
                .read_number(state, field, Sort::Fraction(other))
                .await?;
            if negated {
                let mut negation = Polynomial::default();
                add(&mut negation, read, &Integer::from(-1));
                read = negation;
            }
            return Ok((state, Some(read)));
        }
        Ok((state, None))
    }
}

impl State<'_> {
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
        let (top_scale, bottom_scale) = (Form::constant(top_scale), Form::constant(bottom_scale));
        let operands = [&top, &bottom, &top_scale, &bottom_scale];
        let quotient = match self.made_unknown(EXACT_QUOTIENT, &operands) {
            Some(quotient) => quotient,
            None => {
                let quotient = self.new_rational();
                self.make(EXACT_QUOTIENT, &operands, quotient);
                let mut scaled = multiplied(&single(quotient), divisor);
                add(&mut scaled, dividend.clone(), &Integer::from(-1));
                let form = self.form(scaled);
                self.say_made(Said::Facts(vec![form.negated(), form]));
                quotient
            }
        };
        if positive && !self.is_positive(quotient) {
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
#[waits]
pub(crate) fn stated_law<'w, 'b>(
    reader: Reader<'w, 'b>,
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
    let of_type = reader.mention(former.0, former.1).await?;
    let type_ = reader.declared_type(law, Instance::OWN).await?;
    let Node::FunctionType { closure, .. } = reader
        .store()
        .node_as_it_stands(reader.weak_head(type_).await?.value())
    else {
        return Ok(false);
    };
    let hole = Hole::new(reader);
    let state = State::new(reader.region, reader.depth, FrozenMap::new());
    let (state, types, values) = hole.opened(state, closure).await?;
    let result = reader.result(closure, values).await?;
    let depth = state.depth;
    Ok(match stated {
        FractionLaw::BottomPositive | FractionLaw::TopPositive => {
            let (&[x_type], &[x]) = (types, values) else {
                return Ok(false);
            };
            let (member, sort) = if stated == FractionLaw::TopPositive {
                (top, number)
            } else {
                (bottom, Sort::Natural)
            };
            if !reader
                .compare(depth, x_type, of_type, Comparison::Same)
                .await?
            {
                return Ok(false);
            }
            let read = member_called(reader, member, x).await?;
            let (state, expected) = {
                let (mut state, read) = hole.read_number(state, read, sort).await?;
                let expected = reader.own(state.positive(&read));
                (state, expected)
            };
            let (_, said) = hole.says(state, result).await?;
            said.is_some_and(|said| said == [expected.clone()])
        }
        FractionLaw::KeepsRatio { above } => {
            if values.len() != 3 + usize::from(above) {
                return Ok(false);
            }
            let (t, b) = (values[0], values[1]);
            let (state, t_read) = hole.read_number(state, t, number).await?;
            let t_read = reader.own(t_read);
            let (mut state, b_read) = hole.read_number(state, b, Sort::Natural).await?;
            let b_read = reader.own(b_read);
            // Each binder that is a fact, with the fact it is to say.
            let mut facts: FrozenArray<'w, (Value, &'w Form)> = FrozenArray::new();
            if above {
                let fact = reader.own(state.positive(t_read));
                facts = facts.push(reader, (types[2], fact));
            }
            let fact = reader.own(state.positive(b_read));
            facts = facts.push(reader, (types[types.len() - 1], fact));
            for &(binder, fact) in facts.read() {
                let (read, said) = hole.says(state, binder).await?;
                state = read;
                if !said.is_some_and(|said| said == [fact.clone()]) {
                    return Ok(false);
                }
            }
            let function = reader.mention(fraction, Instance::OWN).await?;
            let made = reader.apply(function, reader.freeze(&[t, b])).await?;
            let top_made = member_called(reader, top, made).await?;
            let (state, top_made) = hole.read_number(state, top_made, number).await?;
            let top_made = reader.own(top_made);
            let bottom_made = member_called(reader, bottom, made).await?;
            let (state, expected) = {
                let (mut state, bottom_made) =
                    hole.read_number(state, bottom_made, Sort::Natural).await?;
                let expected = reader.own(state.equal(
                    multiplied(top_made, b_read),
                    multiplied(t_read, &bottom_made),
                ));
                (state, expected)
            };
            let (_, said) = hole.says(state, result).await?;
            said.as_ref() == Some(expected)
        }
        FractionLaw::OneSpelling => {
            let (&[a_type, b_type, cross], &[a, b, _]) = (types, values) else {
                return Ok(false);
            };
            if !(reader
                .compare(depth, a_type, of_type, Comparison::Same)
                .await?
                && reader
                    .compare(depth, b_type, of_type, Comparison::Same)
                    .await?)
            {
                return Ok(false);
            }
            let mut state = state;
            let mut read: FrozenArray<'w, &'w Polynomial> = FrozenArray::new();
            for (member, at, sort) in [
                (top, a, number),
                (bottom, b, Sort::Natural),
                (top, b, number),
                (bottom, a, Sort::Natural),
            ] {
                let value = member_called(reader, member, at).await?;
                let (next, number) = hole.read_number(state, value, sort).await?;
                state = next;
                read = read.push(reader, reader.own(number));
            }
            let expected =
                reader.own(state.equal(multiplied(read[0], read[1]), multiplied(read[2], read[3])));
            let crossed = {
                let (_, said) = hole.says(state, cross).await?;
                said.as_ref() == Some(expected)
            };
            if !crossed {
                return Ok(false);
            }
            let result = reader.weak_head(result).await?.value();
            let Node::Rigid {
                global, arguments, ..
            } = reader.store().node_as_it_stands(result)
            else {
                return Ok(false);
            };
            let [equal_of, left, right] = *reader.store().list(arguments) else {
                return Ok(false);
            };
            matches!(reader.known(global), Some(Known::Equal { .. }))
                && reader
                    .compare(depth, equal_of, of_type, Comparison::Same)
                    .await?
                && reader.compare(depth, left, a, Comparison::Same).await?
                && reader.compare(depth, right, b, Comparison::Same).await?
        }
    })
}

impl<'w> Hole<'w, '_> {
    /// What a binder or a result says, as facts.
    #[waits]
    fn says(self, state: State<'w>, value: Value) -> Result<(State<'w>, Option<Vec<Form>>), Wrong> {
        let (state, said) = self.proposition(state, value).await?;
        let facts = match facts_of(said) {
            Said::Facts(forms) => Some(forms),
            _ => None,
        };
        Ok((state, facts))
    }
}

impl State<'_> {
    /// `p - 1 >= 0`.
    fn positive(&mut self, polynomial: &Polynomial) -> Form {
        let mut fact = polynomial.clone();
        add(&mut fact, constant(Integer::ONE), &Integer::from(-1));
        self.form(fact)
    }

    /// `left - right` and its negation, as an `Equal` says.
    fn equal(&mut self, mut left: Polynomial, right: Polynomial) -> Vec<Form> {
        add(&mut left, right, &Integer::from(-1));
        let form = self.form(left);
        vec![form.negated(), form]
    }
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
#[waits]
fn member_called<'w, 'b>(
    reader: Reader<'w, 'b>,
    (member, instance): (Global, Instance),
    value: Value,
) -> Result<Value, Wrong> {
    let function = reader.mention(member, instance).await?;
    reader.apply(function, reader.freeze(&[value])).await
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
