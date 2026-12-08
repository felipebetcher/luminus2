//! **A number** is read the same way into a polynomial over atoms: a
//! closed number is its value, `.Successor` one more, the sum and the
//! signed difference their parts, `.NonNegative(n)` the `n` and
//! `.Negative(p)` `-1 - p`, a product the product of its two
//! polynomials, multiplied out. The difference of the `Natural` that
//! holds the proof that `b <= a` is `a - b`, whatever the proof, and at
//! the extent of decided arithmetic a fact made that it is not below
//! zero; on closed operands it is what it computes to. Its role is
//! checked by its body, under its proof read as a fact
//! (`stated_guarded_difference`), as the difference of a fraction type
//! with no sign is. `truncated_difference(a, b)` is an
//! unknown `d` with two guarded facts, `d = a - b` where `a >= b` and
//! `d = 0` where `a < b`, or `a - b` itself where that is never below
//! zero or a fact the reading made states it; `half(n)` an unknown `h`
//! with `2h <= n <= 2h + 1`, and two calls on the same polynomials are
//! one unknown.
//!
//! Time: O(the heads read); a product O(the monomials of one times those
//! of the other), and a truncated difference O(the facts made).
//!
//! tidy(as_it_stands): the one reader of numbers: a step of a comparison or of a decider's reading:
//! an unknown it meets is noted (`Readings::met`), and the one maker of "apart" or of a refutation
//! answers blocked where its reading met one (`different_after`, `Failure::refuted`)

use crate::arithmetic::quotients::by_signs;
use crate::arithmetic::quotients::counted;
use crate::arithmetic::quotients::quotient;
use crate::arithmetic::quotients::remainder;
use crate::arithmetic::reader::Atoms;
use crate::arithmetic::reader::Extent;
use crate::arithmetic::reader::OperationCall;
use crate::arithmetic::reader::Polynomial;
use crate::arithmetic::reader::Reader;
use crate::arithmetic::reader::Said;
use crate::arithmetic::reader::Sort;
use crate::arithmetic::reader::Source;
use crate::arithmetic::reader::StandsFor;
use crate::arithmetic::reader::Unread;
use crate::layer::Converting;
use crate::rules_only::KnownForRules;
use crate::value::{Elimination, Global, Head, Value};
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::Wrong;
use luminus_structures::{Integer, Rational};
use luminus_terms::arithmetic::{Form, Guarded};
use luminus_terms::{Known, Operation};
use luminus_values::numbers::Computed;

pub(super) fn constant(value: Integer) -> Polynomial {
    ratio(Rational::whole(value))
}

/// A rational constant.
pub(super) fn ratio(value: Rational) -> Polynomial {
    let mut polynomial = Polynomial::default();
    if !value.is_zero() {
        polynomial.insert(Vec::new(), value);
    }
    polynomial
}

/// Whether a polynomial is a constant.
fn is_constant(polynomial: &Polynomial) -> bool {
    polynomial.keys().all(Vec::is_empty)
}

/// A product read linearly: of two polynomials where one is a constant,
/// none otherwise, and the call is an atom.
pub(super) fn product_by_closed(left: &Polynomial, right: &Polynomial) -> Option<Polynomial> {
    (is_constant(left) || is_constant(right)).then(|| multiplied(left, right))
}

/// The polynomial of an atom of a sort: its unknown, and for the
/// `Integer` the difference of its two.
pub(super) fn atom_polynomial(unknown: u32, sort: Sort) -> Polynomial {
    match sort {
        Sort::Natural | Sort::Fraction(_) => single(unknown),
        Sort::Integer => {
            let mut difference = single(unknown);
            add(&mut difference, single(unknown + 1), &Integer::from(-1));
            difference
        }
    }
}

pub(super) fn single(unknown: u32) -> Polynomial {
    let mut polynomial = Polynomial::default();
    polynomial.insert(vec![unknown], Rational::whole(Integer::ONE));
    polynomial
}

pub(super) fn add(polynomial: &mut Polynomial, other: Polynomial, times: &Integer) {
    let times = Rational::whole(times.clone());
    for (product, coefficient) in other {
        let sum = polynomial.get(&product).map_or_else(
            || coefficient.times(&times),
            |known| known.plus(&coefficient.times(&times)),
        );
        if sum.is_zero() {
            polynomial.remove(&product);
        } else {
            polynomial.insert(product, sum);
        }
    }
}

pub(super) fn multiplied(left: &Polynomial, right: &Polynomial) -> Polynomial {
    let mut product = Polynomial::default();
    for (one, of_one) in left {
        for (other, of_other) in right {
            let mut factors = one.clone();
            factors.extend_from_slice(other);
            factors.sort_unstable();
            let mut term = Polynomial::default();
            term.insert(factors, of_one.times(of_other));
            add(&mut product, term, &Integer::ONE);
        }
    }
    product
}

/// The tags of the calls read as unknowns.
// tidy(constant): which call a reading made an unknown of, in the key of the calls read
const TRUNCATED: u8 = 0;
const HALF: u8 = 1;
pub(super) const QUOTIENT: u8 = 2;
pub(super) const REMAINDER: u8 = 3;
pub(super) const EXACT_QUOTIENT: u8 = 4;
/// A function read in cases, by its place among them above this
/// (`cases_tag`).
const CASES: u8 = 5;

impl<'s> Converting<'_, 's> {
    /// A call of an operation conversion reads, with every operand: the
    /// operation and the member of the system it is stated of. Of the
    /// `Natural`, a call the machine computes (`State::computed_call`),
    /// which a check of its own equations does not, or the difference
    /// that holds its proof. O(1).
    pub(super) fn linear_operation(
        &mut self,
        neutral: crate::value::Neutral,
    ) -> Result<Option<(Operation, Global)>, Wrong> {
        if let Some(call) = self.machine.computed_call(self.writer, neutral) {
            return Ok(match call.computed() {
                Computed::Operation(
                    operation @ (Operation::Sum
                    | Operation::Product { .. }
                    | Operation::SignedDifference { .. }),
                ) => Some((operation, self.machine.call_system(self.writer, &call)?)),
                Computed::Operation(_) | Computed::NumberOf(_) => None,
            });
        }
        let node = self.machine.region()[neutral];
        let Some(arguments) = node.elimination().and_then(Elimination::arguments) else {
            return Ok(None);
        };
        let global = match (node.head(), node.of()) {
            (Head::Definition(mention), Some(of)) => {
                let below = self.machine.region()[of];
                if below.of().is_some() || below.elimination().is_some() {
                    return Ok(None);
                }
                mention.global()
            }
            _ => return Ok(None),
        };
        let Some(Known::Operation { operation, of }) = self.known_name(global) else {
            return Ok(None);
        };
        let of = self.companion(global, of)?;
        let operands = match (operation, self.known_name(of)) {
            // The difference of the `Natural` that holds its proof; the
            // truncated one is a call the machine computes, above.
            (Operation::Difference, Some(Known::Natural)) => 3,
            (Operation::Sum | Operation::Product { .. }, Some(Known::Integer { .. })) => 2,
            (Operation::Negation, Some(Known::Integer { .. })) => 1,
            (Operation::Sum | Operation::Product { .. }, Some(Known::Fraction { .. })) => 2,
            (Operation::Difference, Some(Known::Fraction { signed, .. })) => {
                if signed {
                    2
                } else {
                    3
                }
            }
            (Operation::Negation | Operation::Half, Some(Known::Fraction { .. })) => 1,
            _ => return Ok(None),
        };
        Ok((arguments.count() == operands).then_some((operation, of)))
    }

    /// Whether a factor of a product is closed, each read apart: so a
    /// product conversion reads as an atom has registered no atom of its
    /// own factors, which it would be compared with.
    pub(super) fn closed_factor(
        &mut self,
        reader: &Reader,
        factors: &[Value],
        sort: Sort,
    ) -> Result<bool, Wrong> {
        for &factor in factors {
            let mut apart = Reader::new(None);
            apart.extent = reader.extent;
            apart.fractions.clone_from(&reader.fractions);
            if let Ok(read) = self.nested(|check| check.read_number(&mut apart, factor, sort))?
                && is_constant(&read)
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// A call, with every operand, of a member stated to be a function
    /// of the `Integer` read by its rule, but the member whose statement
    /// is checked. O(1).
    pub(super) fn operation_call(
        &mut self,
        reader: &Reader,
        neutral: crate::value::Neutral,
    ) -> Result<Option<OperationCall>, Wrong> {
        let Some((global, operands)) = self.defined_call(reader, neutral)? else {
            return Ok(None);
        };
        let Some(Known::Operation { operation, of }) = self.known_name(global) else {
            return Ok(None);
        };
        let of = self.companion(global, of)?;
        let system = match self.known_name(of) {
            Some(Known::Natural) => Sort::Natural,
            Some(Known::Integer { .. }) => Sort::Integer,
            _ => return Ok(None),
        };
        match sorts(operation, system) {
            Some(sorts) if sorts.len() + proofs(operation, system) == operands.len() => {
                let mut operands = operands;
                operands.truncate(sorts.len());
                Ok(Some((operation, system, operands)))
            }
            _ => Ok(None),
        }
    }

    /// A call of a definition at its operands, but of the member whose
    /// statement is checked. O(the operands).
    pub(super) fn defined_call(
        &mut self,
        reader: &Reader,
        neutral: crate::value::Neutral,
    ) -> Result<Option<(Global, Vec<Value>)>, Wrong> {
        let node = self.machine.region()[neutral];
        let Some(arguments) = node.elimination().and_then(Elimination::arguments) else {
            return Ok(None);
        };
        let global = match (node.head(), node.of()) {
            (Head::Definition(mention), Some(of)) => {
                let below = self.machine.region()[of];
                if below.of().is_some() || below.elimination().is_some() {
                    return Ok(None);
                }
                mention.global()
            }
            _ => return Ok(None),
        };
        if reader
            .excluded
            .is_some_and(|excluded| self.machine.same_global(excluded, global))
        {
            return Ok(None);
        }
        let operands = (0..arguments.count())
            .map(|position| {
                self.machine
                    .region()
                    .argument(arguments, position)
                    .ok_or(Wrong::malformed())
            })
            .collect::<Result<_, _>>()?;
        Ok(Some((global, operands)))
    }

    /// A number read at a sort, or what it was read as where it was met
    /// before (`Reader::read`).
    pub(super) fn read_number(
        &mut self,
        reader: &mut Reader,
        value: Value,
        sort: Sort,
    ) -> Result<Result<Polynomial, Unread>, Wrong> {
        let met = self.machine.force(self.writer, value)?;
        let shape = self
            .machine
            .shape_number(self.writer, &mut reader.shapes, met)?;
        if let Some((_, read)) = reader.read.of((shape, sort)).into_iter().next() {
            return Ok(read);
        }
        reader.level += 1;
        let read = self.read_number_once(reader, met, sort);
        reader.level -= 1;
        let read = read?;
        reader.read.push((shape, sort), met, read.clone());
        self.state_bounded(reader)?;
        Ok(read)
    }

    /// States what the facts prove of the `depth`s this reading made
    /// atoms of (`Reader::bounded`), each where its fact was read: the
    /// atom is read now, so reading the statement reads it as met.
    fn state_bounded(&mut self, reader: &mut Reader) -> Result<(), Wrong> {
        let mut pending = Vec::new();
        while let Some(&(level, proved, source)) = reader.bounded.last()
            && level > reader.level
        {
            reader.bounded.pop();
            pending.push((proved, source));
        }
        for (proved, source) in pending.into_iter().rev() {
            let around = std::mem::replace(&mut reader.source, source);
            let stated = match self.proposition(reader, proved) {
                Ok(Ok(said)) => {
                    reader.say(said);
                    Ok(())
                }
                Ok(Err(Unread)) => Ok(()),
                Err(wrong) => Err(wrong),
            };
            reader.source = around;
            stated?;
        }
        Ok(())
    }

    /// A number read once: the closed part of each layer of
    /// `.Successor`s and offsets is added up in a loop, and what is under
    /// the last layer is read (`read_layered`). So the depth of a reading
    /// follows the operations of the number, never its value: a number
    /// that unfolds one `.Successor` at a time, as a sum the run computes
    /// by its definition does, is a turn of the loop for each.
    fn read_number_once(
        &mut self,
        reader: &mut Reader,
        value: Value,
        sort: Sort,
    ) -> Result<Result<Polynomial, Unread>, Wrong> {
        if let Sort::Fraction(fraction) = sort {
            return self.read_fraction(reader, value, fraction);
        }
        let mut offset = Polynomial::default();
        let read = self.read_layered(reader, value, sort, &mut offset)?;
        Ok(read.map(|mut read| {
            add(&mut read, offset, &Integer::ONE);
            read
        }))
    }

    // tidy(decides opened_value): a value read as a number
    fn read_layered(
        &mut self,
        reader: &mut Reader,
        value: Value,
        sort: Sort,
        offset: &mut Polynomial,
    ) -> Result<Result<Polynomial, Unread>, Wrong> {
        let mut met = self.machine.force(self.writer, value)?;
        let mut value = met;
        let (linear, opens) = match reader.extent {
            Extent::Whole => (false, true),
            Extent::Linear { opens } => (true, opens),
        };
        // A value that computes is read at its weak head, which its cell
        // keeps; one that waits is opened a step at a time below.
        if linear && opens {
            let weak = self.weak_head(value)?;
            if weak.as_it_stands().neutral().is_none() {
                value = weak;
            }
        }
        loop {
            self.machine.step()?;
            if self.machine.flexible(value).is_some() {
                return Ok(Err(Unread));
            }
            // A number of the `Natural`, or one more than a value.
            let layer = self.machine.layer(self.writer, value);
            if layer.of().is_some() {
                let closed = constant(Integer::from_natural(layer.closed()));
                let Some(rest) = layer.rest() else {
                    return Ok(Ok(closed));
                };
                add(offset, closed, &Integer::ONE);
                met = self.machine.force(self.writer, rest)?;
                value = met;
                if linear && opens {
                    let weak = self.weak_head(value)?;
                    if weak.as_it_stands().neutral().is_none() {
                        value = weak;
                    }
                }
                continue;
            }
            if let Some((number, field)) = self.integer_constructor(value) {
                let field =
                    match self.nested(|check| check.read_number(reader, field, Sort::Natural))? {
                        Ok(field) => field,
                        Err(unread) => return Ok(Err(unread)),
                    };
                if number == crate::enumerations::IntegerForm::Negative {
                    let mut negative = constant(Integer::from(-1));
                    add(&mut negative, field, &Integer::from(-1));
                    return Ok(Ok(negative));
                }
                return Ok(Ok(field));
            }
            if let Some(neutral) = value.as_it_stands().neutral()
                && let Some(call) = self.machine.computed_call(self.writer, neutral)
            {
                let operands: Vec<Value> = (0..call.operands())
                    .map(|position| self.machine.operand(&call, position))
                    .collect::<Result<_, _>>()?;
                let mut read = Vec::with_capacity(operands.len());
                // Conversion reads what keeps a form linear; the rest of
                // what the `Natural` computes is an atom to it.
                if linear
                    && !matches!(
                        call.computed(),
                        Computed::Operation(
                            Operation::Sum
                                | Operation::SignedDifference { .. }
                                | Operation::Product { .. }
                        )
                    )
                {
                    break;
                }
                if linear
                    && matches!(
                        call.computed(),
                        Computed::Operation(Operation::Product { .. })
                    )
                    && !self.closed_factor(reader, &operands, Sort::Natural)?
                {
                    break;
                }
                if matches!(
                    call.computed(),
                    Computed::Operation(Operation::Sum)
                        | Computed::Operation(Operation::SignedDifference { .. })
                        | Computed::Operation(Operation::Product { .. })
                        | Computed::Operation(Operation::Difference)
                        | Computed::Operation(Operation::Half)
                        | Computed::Operation(Operation::QuotientCount)
                        | Computed::Operation(Operation::RemainderCount)
                ) {
                    for operand in &operands {
                        match self
                            .nested(|check| check.read_number(reader, *operand, Sort::Natural))?
                        {
                            Ok(polynomial) => read.push(polynomial),
                            Err(unread) => return Ok(Err(unread)),
                        }
                    }
                }
                let mut read = read.into_iter();
                let mut next = || read.next().unwrap_or_default();
                match call.computed() {
                    Computed::Operation(Operation::Sum) => {
                        let mut sum = next();
                        add(&mut sum, next(), &Integer::ONE);
                        return Ok(Ok(sum));
                    }
                    Computed::Operation(Operation::SignedDifference { .. }) => {
                        let mut difference = next();
                        add(&mut difference, next(), &Integer::from(-1));
                        return Ok(Ok(difference));
                    }
                    Computed::Operation(Operation::Product { .. }) => {
                        let (left, right) = (next(), next());
                        if linear {
                            match product_by_closed(&left, &right) {
                                Some(product) => return Ok(Ok(product)),
                                None => break,
                            }
                        }
                        reader.reading.calls.push(value);
                        return Ok(Ok(multiplied(&left, &right)));
                    }
                    // On closed numbers each is the number it computes
                    // to, whether or not it was computed before.
                    Computed::Operation(Operation::Difference) => {
                        let (left, right) = (next(), next());
                        let (left, right) = (reader.form(left), reader.form(right));
                        if left.is_constant() && right.is_constant() {
                            let difference = left.constant.minus(&right.constant);
                            return Ok(Ok(constant(if difference.is_negative() {
                                Integer::ZERO
                            } else {
                                difference
                            })));
                        }
                        let difference = truncated(reader, left, right);
                        return Ok(Ok(polynomial_of(reader, &difference)));
                    }
                    Computed::Operation(Operation::Half) => {
                        let whole = reader.form(next());
                        if whole.is_constant() {
                            return Ok(Ok(constant(
                                whole.constant.floor_divided(&Integer::from(2)).0,
                            )));
                        }
                        return Ok(Ok(single(half(reader, whole))));
                    }
                    Computed::Operation(Operation::QuotientCount) => {
                        let forms: Vec<Form> = (0..4).map(|_| reader.form(next())).collect();
                        if let Some(read) = counted(reader, &forms, true) {
                            return Ok(Ok(read));
                        }
                    }
                    Computed::Operation(Operation::RemainderCount) => {
                        let forms: Vec<Form> = (0..3).map(|_| reader.form(next())).collect();
                        let forms = [
                            forms[0].clone(),
                            forms[1].clone(),
                            Form::default(),
                            forms[2].clone(),
                        ];
                        if let Some(read) = counted(reader, &forms, false) {
                            return Ok(Ok(read));
                        }
                    }
                    Computed::Operation(_) | Computed::NumberOf(_) => {}
                }
            }
            if let Some(neutral) = value.as_it_stands().neutral()
                && let Some((operation, system, operands)) = self.operation_call(reader, neutral)?
                && !matches!(operation, Operation::LessOrEqual { .. })
            {
                let linear_operation = matches!(
                    (operation, system),
                    (
                        Operation::Sum | Operation::Negation | Operation::Product { .. },
                        _
                    ) | (Operation::Difference, Sort::Natural)
                );
                if linear && !linear_operation {
                    break;
                }
                if linear
                    && matches!(operation, Operation::Product { .. })
                    && !self.closed_factor(reader, &operands, system)?
                {
                    break;
                }
                if !linear
                    && matches!(
                        operation,
                        Operation::Product { .. }
                            | Operation::Quotient
                            | Operation::Remainder
                            | Operation::FlooredQuotient
                            | Operation::Modulo
                    )
                {
                    reader.reading.calls.push(value);
                }
                let mut read = Vec::with_capacity(operands.len());
                let sorts = sorts(operation, system).unwrap_or_default();
                for (operand, sort) in operands.into_iter().zip(sorts) {
                    match self.nested(|check| check.read_number(reader, operand, *sort))? {
                        Ok(polynomial) => read.push(polynomial),
                        Err(unread) => return Ok(Err(unread)),
                    }
                }
                if linear && let Operation::Product { .. } = operation {
                    match product_by_closed(&read[0], &read[1]) {
                        Some(product) => return Ok(Ok(product)),
                        None => break,
                    }
                }
                return Ok(Ok(interpret(reader, operation, system, read)));
            }
            if !linear {
                if let Some(read) = self.read_depth(reader, value)? {
                    return Ok(read);
                }
                if let Some(read) = self.read_nodes(reader, value)? {
                    return Ok(read);
                }
            }
            if !opens {
                break;
            }
            // A call that waits and that a rule of computation reads is
            // what the rule gives: met there, an atom as the rule wrote it.
            if let Some(neutral) = value.as_it_stands().neutral()
                && let Some(read) = self.rule_step_where_stuck(neutral)?
            {
                value = self.machine.force(self.writer, read)?;
                met = value;
                continue;
            }
            // What evaluation does not open, a rule that compares may: a
            // declared function whose result names its value, a cast, a
            // checked call (`spine.rs`, `compared_step`). So a closed
            // number is read as what it computes to, as conversion has it.
            let next = match self.opened_value(value)? {
                Some(next) => Some(next),
                None => match value.as_it_stands().neutral() {
                    Some(neutral) => self.compared_step(neutral)?,
                    None => None,
                },
            };
            match next {
                Some(next) => value = self.machine.force(self.writer, next)?,
                None => break,
            }
        }
        // An atom: the value as it was met, or as a rule gave it.
        if !reader.identifies {
            let first = reader.new_atom(met, sort);
            reader.push_atom((met, sort, first, value), None);
            return Ok(Ok(atom_polynomial(first, sort)));
        }
        Ok(self
            .found_atom(reader, met, value, sort)?
            .map(|first| atom_polynomial(first, sort)))
    }

    /// The first unknown of an atom met as `met` and opened to `value`,
    /// found among the atoms met before by its shape as met, then by the
    /// shape of what it opens to, then by conversion with the atoms of its
    /// key; a new atom where none is one with it. The one finding of an
    /// atom, which a reading runs where it meets one and a linear form
    /// kept runs for each of its atoms (`linear_forms.rs`). O(the atoms
    /// of its shape, each a comparison as written) and, where it is new
    /// by its shape, one comparison with each atom of its key.
    pub(super) fn found_atom(
        &mut self,
        reader: &mut Reader,
        met: Value,
        value: Value,
        sort: Sort,
    ) -> Result<Result<u32, Unread>, Wrong> {
        let met_shape = self
            .machine
            .shape_number(self.writer, &mut reader.atom_shapes, met)?;
        let mut by_shape = self.found_by_shape(&reader.atoms_met, (met_shape, sort), met)?;
        let shape = match (by_shape, met == value) {
            (None, false) => {
                let shape =
                    self.machine
                        .shape_number(self.writer, &mut reader.atom_shapes, value)?;
                by_shape = self.found_by_shape(&reader.atoms_met, (shape, sort), value)?;
                Some(shape)
            }
            _ => None,
        };
        let mut found = by_shape;
        // A value new by its shape is compared by conversion with the
        // atoms of its key (`atom_keys.rs`).
        let key = match (found, reader.extent) {
            (None, Extent::Whole) => Some(self.atom_key(&mut reader.keys, value)?),
            _ => None,
        };
        if found.is_none() {
            for place in reader.candidates(key, sort) {
                let (_, _, unknown, opened) = reader.atoms[place];
                match self.atoms_one(reader.extent, opened, value)? {
                    Atoms::One => {
                        found = Some(unknown);
                        break;
                    }
                    Atoms::Waits => return Ok(Err(Unread)),
                    Atoms::Two => {}
                }
            }
        }
        let first = match found {
            Some(first) => first,
            None => {
                let first = reader.new_atom(met, sort);
                reader.push_atom((met, sort, first, value), key);
                first
            }
        };
        if by_shape.is_none() {
            reader.atoms_met.push((met_shape, sort), met, first);
            if let Some(shape) = shape {
                reader.atoms_met.push((shape, sort), value, first);
            }
        }
        Ok(Ok(first))
    }
}

/// The constant a polynomial is, where it is one.
pub(super) fn constant_of(polynomial: &Polynomial) -> Option<Rational> {
    match polynomial.len() {
        0 => Some(Rational::ZERO),
        1 => polynomial.get(&Vec::new()).cloned(),
        _ => None,
    }
}

/// How many operands a function of a fraction type takes: a quotient of a
/// type with a sign takes the proof that its divisor is not zero too.
/// None for an operation no fraction type has.
pub(super) fn arity(function: Operation, signed: bool) -> Option<usize> {
    Some(match function {
        Operation::Half | Operation::Negation | Operation::Inverse => 1,
        Operation::Quotient if signed => 3,
        // The difference of a type with no sign is given the proof that
        // its second value is below its first.
        Operation::Difference if !signed => 3,
        Operation::Sum
        | Operation::Product { .. }
        | Operation::Quotient
        | Operation::Difference => 2,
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
        | Operation::Less => return None,
    })
}

/// What an operation of the `Natural` or the `Integer` read by its rule
/// gives of the polynomials of its operands.
pub(super) fn interpret(
    reader: &mut Reader,
    operation: Operation,
    system: Sort,
    operands: Vec<Polynomial>,
) -> Polynomial {
    let mut operands = operands.into_iter();
    let mut next = || operands.next().unwrap_or_default();
    match (operation, system) {
        (Operation::Negation, _) => {
            let mut negated = Polynomial::default();
            add(&mut negated, next(), &Integer::from(-1));
            negated
        }
        (Operation::Sum, _) => {
            let mut sum = next();
            add(&mut sum, next(), &Integer::ONE);
            sum
        }
        (Operation::Product { .. }, _) => {
            let left = next();
            multiplied(&left, &next())
        }
        // The difference that holds the proof that `b <= a` is `a - b`
        // (`language/theory.md`, Arithmetic), a fact of decided
        // arithmetic; of closed operands it is what it computes to.
        (Operation::Difference, Sort::Natural) => {
            let (a, b) = (reader.form(next()), reader.form(next()));
            if a.is_constant() && b.is_constant() {
                let computed = truncated_of(reader, a, b);
                return polynomial_of(reader, &computed);
            }
            let difference = a.plus(&b.negated());
            if reader.extent == Extent::Whole {
                let source = std::mem::replace(&mut reader.source, Source::Made);
                reader.fact(difference.clone());
                reader.source = source;
            }
            polynomial_of(reader, &difference)
        }
        (Operation::Quotient, Sort::Natural) => {
            let (a, n) = (reader.form(next()), reader.form(next()));
            quotient(reader, a, n)
        }
        (Operation::Remainder, Sort::Natural) => {
            let (a, n) = (reader.form(next()), reader.form(next()));
            remainder(reader, a, n)
        }
        (
            Operation::Quotient
            | Operation::Remainder
            | Operation::FlooredQuotient
            | Operation::Modulo
            | Operation::Minimum
            | Operation::Maximum,
            _,
        ) => {
            let (x, y) = (reader.form(next()), reader.form(next()));
            by_signs(reader, operation, x, y)
        }
        // An order is no number: its fact is read where a proposition is.
        _ => Polynomial::default(),
    }
}

/// The sort of each operand of an operation of the `Natural` or the
/// `Integer` read by its rule; none for one not read so.
pub(super) fn sorts(operation: Operation, system: Sort) -> Option<&'static [Sort]> {
    Some(match (operation, system) {
        (Operation::Quotient | Operation::Remainder | Operation::Difference, Sort::Natural) => {
            &[Sort::Natural, Sort::Natural]
        }
        (Operation::Negation, Sort::Integer) => &[Sort::Integer],
        (
            Operation::Sum
            | Operation::Product { .. }
            | Operation::LessOrEqual { .. }
            | Operation::Quotient
            | Operation::Remainder
            | Operation::Minimum
            | Operation::Maximum,
            Sort::Integer,
        ) => &[Sort::Integer, Sort::Integer],
        (Operation::FlooredQuotient | Operation::Modulo, Sort::Integer) => {
            &[Sort::Integer, Sort::Natural]
        }
        _ => return None,
    })
}

/// How many proofs an operation read by its rule takes after its
/// operands, which the reading does not read: the difference of the
/// `Natural` read so takes the proof that it does not truncate.
fn proofs(operation: Operation, system: Sort) -> usize {
    usize::from((operation, system) == (Operation::Difference, Sort::Natural))
}

/// The sort of what an operation read by its rule gives.
pub(super) fn result_sort(operation: Operation, system: Sort) -> Sort {
    match (operation, system) {
        (_, Sort::Natural) | (Operation::Modulo, _) => Sort::Natural,
        _ => Sort::Integer,
    }
}

/// The tag of an operation of the `Integer` read in cases (`by_signs`):
/// two calls of one operation on the same forms are one unknown.
pub(super) fn cases_tag(operation: Operation) -> u8 {
    CASES
        + match operation {
            Operation::Quotient => 0,
            Operation::Remainder => 1,
            Operation::FlooredQuotient => 2,
            Operation::Modulo => 3,
            Operation::Minimum => 4,
            Operation::Sum
            | Operation::Difference
            | Operation::SignedDifference { .. }
            | Operation::Negation
            | Operation::Product { .. }
            | Operation::Half
            | Operation::Maximum
            | Operation::Inverse
            | Operation::PowerOfTwo { .. }
            | Operation::QuotientCount
            | Operation::RemainderCount
            | Operation::LessOrEqual { .. }
            | Operation::Less => 5,
        }
}

/// Whether a form is at least zero at every natural value of its
/// unknowns.
pub(super) fn never_negative(form: &Form) -> bool {
    !form.constant.is_negative() && form.terms.iter().all(|(_, of)| !of.is_negative())
}

/// Whether a form is below zero at every natural value of its unknowns.
pub(super) fn always_negative(form: &Form) -> bool {
    form.constant.is_negative() && form.terms.iter().all(|(_, of)| !of.is_positive())
}

/// The polynomial of a form, each unknown that stands for a product
/// written as its factors, so a product is never the factor of another.
pub(super) fn polynomial_of(reader: &Reader, form: &Form) -> Polynomial {
    let mut polynomial = constant(form.constant.clone());
    for (unknown, coefficient) in &form.terms {
        let monomial = match &reader.reading.unknowns[*unknown as usize] {
            StandsFor::Product(factors) => factors.clone(),
            StandsFor::Natural(_)
            | StandsFor::Above(_)
            | StandsFor::Below(_)
            | StandsFor::Made
            | StandsFor::Fraction(_) => vec![*unknown],
        };
        let mut term = Polynomial::default();
        term.insert(monomial, Rational::whole(Integer::ONE));
        add(&mut polynomial, term, coefficient);
    }
    polynomial
}

/// The guards that a form is at least zero, none where it always is.
pub(super) fn guard(form: Form) -> Vec<Form> {
    if never_negative(&form) {
        Vec::new()
    } else {
        vec![form]
    }
}

/// A truncated difference of two forms: the number where both are
/// closed, and the unknown of `truncated` otherwise.
pub(super) fn truncated_of(reader: &mut Reader, a: Form, b: Form) -> Form {
    if a.is_constant() && b.is_constant() {
        let difference = a.constant.minus(&b.constant);
        return Form::constant(if difference.is_negative() {
            Integer::ZERO
        } else {
            difference
        });
    }
    truncated(reader, a, b)
}

/// `-t - 1`: what a fact `t >= 0` that does not hold says.
pub(super) fn negation(form: &Form) -> Form {
    form.negated().plus(&Form::constant(Integer::from(-1)))
}

/// `truncated_difference(a, b)`: `a - b` where a fact this reading made
/// states `a - b >= 0` with no guard, as the quotient it made states of a
/// remainder; and otherwise an unknown `d` with its two guarded facts
/// where it is new. Only what the reading made is looked at, so the
/// hypotheses read change nothing here.
fn truncated(reader: &mut Reader, a: Form, b: Form) -> Form {
    let difference = a.plus(&b.negated());
    let stated = reader
        .reading
        .problem
        .facts
        .iter()
        .zip(&reader.reading.facts)
        .any(|(fact, source)| {
            *source == Source::Made
                && fact.terms == difference.terms
                && fact.constant <= difference.constant
        });
    if stated || never_negative(&difference) {
        return difference;
    }
    let key = (TRUNCATED, vec![a.clone(), b.clone()]);
    if let Some(unknown) = reader.made.get(&key) {
        return Form::unknown(*unknown);
    }
    let unknown = reader.new_unknown(StandsFor::Made);
    reader.made.insert(key, unknown);
    let d = Form::unknown(unknown);
    let source = std::mem::replace(&mut reader.source, Source::Made);
    reader.say(Said::Guarded(Guarded {
        guards: vec![difference.clone()],
        terms: vec![d.plus(&difference.negated()), difference.plus(&d.negated())],
    }));
    reader.say(Said::Guarded(Guarded {
        guards: vec![negation(&difference)],
        terms: vec![d.negated()],
    }));
    reader.source = source;
    Form::unknown(unknown)
}

/// The unknown of `half(n)`, with its two facts where it is new.
fn half(reader: &mut Reader, whole: Form) -> u32 {
    let key = (HALF, vec![whole.clone()]);
    if let Some(unknown) = reader.made.get(&key) {
        return *unknown;
    }
    let unknown = reader.new_unknown(StandsFor::Made);
    reader.made.insert(key, unknown);
    let twice = Form::unknown(unknown).times(&Integer::from(2));
    let source = std::mem::replace(&mut reader.source, Source::Made);
    reader.fact(whole.plus(&twice.negated()));
    reader.fact(
        twice
            .plus(&Form::constant(Integer::ONE))
            .plus(&whole.negated()),
    );
    reader.source = source;
    unknown
}

/// What of `polynomials.rs` the layers of the rules above conversion run,
/// and whoever drives the rules cannot: `luminus_rules` does not
/// re-export it. Each method is written once, in the `impl` below.
pub trait PolynomialsForRules<'s> {
    /// A value read as a closed integer: whether it is below zero, and
    /// its magnitude; none where it is not closed. O(what the reading
    /// reads).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    fn closed_integer(&mut self, value: Value) -> Result<Option<(bool, Vec<u32>)>, Wrong>;
}

impl<'s> PolynomialsForRules<'s> for Converting<'_, 's> {
    fn closed_integer(&mut self, value: Value) -> Result<Option<(bool, Vec<u32>)>, Wrong> {
        let mut reader = Reader::new(None);
        reader.extent = Extent::Linear { opens: true };
        let Ok(read) = self.read_number(&mut reader, value, Sort::Integer)? else {
            return Ok(None);
        };
        Ok(constant_of(&read).and_then(|constant| {
            constant
                .is_whole()
                .then(|| constant.numerator().clone())
                .map(|top| (top.is_negative(), top.magnitude()))
        }))
    }
}
