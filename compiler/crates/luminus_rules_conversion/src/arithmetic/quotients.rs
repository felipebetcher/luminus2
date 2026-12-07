//! **A quotient** of `a` by `n`, rounded down, is an unknown `q` with
//! `n·q <= a <= n·q + n - 1`, guarded by `a >= 0` and `n >= 1` where
//! those are not known, and `q = 0` where `n <= 0`; the remainder of the
//! same `a` and `n` is `a - n·q`, so the two share `q`. Of two closed
//! forms each is its number, as any closed number is read. `quotient_count`
//! and `remainder_count`, which the quotients of the `Natural` are
//! defined by, are read the same way where their countdown starts at
//! most at the divisor. A function of the `Integer` that reads the signs
//! of its operands (a quotient, a remainder, the minimum and the maximum)
//! is read in a case for each sign that is not known, each case the
//! polynomial its definition gives of the magnitudes; one case is that
//! polynomial, and several a new integer with a guarded fact for each.
//! So where its operands are constructors it is one polynomial, which is
//! what `stated_by_reading` compares with its definition. Anything
//! else is opened one step; where it is stuck it is an atom, the value as
//! it was met, and two atoms are one where they convert as they stand.
//! An atom of the `Natural` is an unknown, one of the `Integer` two,
//! `u - v`. A monomial of two unknowns or more is an unknown of its own,
//! the same for the same factors.
//!
//! Time: O(the heads read), and a function read by cases at most four
//! cases.

use crate::arithmetic::polynomials::QUOTIENT;
use crate::arithmetic::polynomials::REMAINDER;
use crate::arithmetic::polynomials::add;
use crate::arithmetic::polynomials::always_negative;
use crate::arithmetic::polynomials::cases_tag;
use crate::arithmetic::polynomials::constant;
use crate::arithmetic::polynomials::guard;
use crate::arithmetic::polynomials::multiplied;
use crate::arithmetic::polynomials::negation;
use crate::arithmetic::polynomials::never_negative;
use crate::arithmetic::polynomials::polynomial_of;
use crate::arithmetic::polynomials::single;
use crate::arithmetic::polynomials::truncated_of;
use crate::arithmetic::reader::Polynomial;
use crate::arithmetic::reader::Reader;
use crate::arithmetic::reader::Said;
use crate::arithmetic::reader::Source;
use crate::arithmetic::reader::StandsFor;
use luminus_structures::Integer;
use luminus_terms::Operation;
use luminus_terms::arithmetic::{Form, Guarded};

/// `a / n` rounded down, of forms whose values are natural where it is
/// read: `0` by zero, the number it is of two closed forms
/// (`closed_division`), and otherwise an unknown `q` with `a - n·q >= 0`
/// and `n·q + n - 1 - a >= 0`, guarded by `a >= 0` and `n >= 1` where they
/// are not known, and `q = 0` where `n` is not above zero. A quotient and
/// a remainder of the same forms share `q`.
pub(super) fn quotient(reader: &mut Reader, a: Form, n: Form) -> Polynomial {
    if n.is_constant() && n.constant.is_zero() {
        return Polynomial::default();
    }
    if let Some((quotient, _)) = closed_division(&a, &n) {
        return constant(quotient);
    }
    single(quotient_unknown(reader, a, n))
}

/// The quotient and the remainder of two closed forms, the dividend at
/// least zero, as the facts of `quotient_unknown` and `remainder` fix
/// them: rounded down by a divisor above zero, `0` and the dividend by
/// one that is not. A closed number is read as the number it computes to
/// (module top), so `2 / 1` read inside a closed part is `2`, and no
/// unknown with its guarded facts. None for any other.
fn closed_division(a: &Form, n: &Form) -> Option<(Integer, Integer)> {
    if !a.is_constant() || !n.is_constant() || a.constant.is_negative() {
        return None;
    }
    if n.constant < Integer::ONE {
        return Some((Integer::ZERO, a.constant.clone()));
    }
    Some(a.constant.floor_divided(&n.constant))
}

fn quotient_unknown(reader: &mut Reader, a: Form, n: Form) -> u32 {
    let key = (QUOTIENT, vec![a.clone(), n.clone()]);
    if let Some(unknown) = reader.made.get(&key) {
        return *unknown;
    }
    let q = reader.new_unknown(StandsFor::Made);
    reader.made.insert(key, q);
    let times = reader.form(multiplied(&polynomial_of(reader, &n), &single(q)));
    let below = a.plus(&times.negated());
    let above = times
        .plus(&n)
        .plus(&Form::constant(Integer::from(-1)))
        .plus(&a.negated());
    let positive = n.plus(&Form::constant(Integer::from(-1)));
    let source = std::mem::replace(&mut reader.source, Source::Made);
    let mut guards = guard(a.clone());
    guards.extend(guard(positive.clone()));
    reader.say(Said::Guarded(Guarded {
        guards,
        terms: vec![below, above],
    }));
    if !never_negative(&positive) {
        reader.say(Said::Guarded(Guarded {
            guards: vec![n.negated()],
            terms: vec![Form::unknown(q).negated()],
        }));
    }
    reader.source = source;
    q
}

/// What `a / n` rounded down leaves: `a - n·q`, or `a` by zero. By a
/// form that may be zero, an unknown `r`, `a - n·q` where `n >= 1` and
/// `a` where `n <= 0`.
pub(super) fn remainder(reader: &mut Reader, a: Form, n: Form) -> Polynomial {
    if n.is_constant() && n.constant.is_zero() {
        return polynomial_of(reader, &a);
    }
    if let Some((_, remainder)) = closed_division(&a, &n) {
        return constant(remainder);
    }
    let positive = n.plus(&Form::constant(Integer::from(-1)));
    let q = quotient_unknown(reader, a.clone(), n.clone());
    let mut left = polynomial_of(reader, &a);
    add(
        &mut left,
        multiplied(&polynomial_of(reader, &n), &single(q)),
        &Integer::from(-1),
    );
    if never_negative(&positive) {
        return left;
    }
    let key = (REMAINDER, vec![a.clone(), n.clone()]);
    if let Some(unknown) = reader.made.get(&key) {
        return single(*unknown);
    }
    let r = reader.new_unknown(StandsFor::Made);
    reader.made.insert(key, r);
    let left = reader.form(left);
    let source = std::mem::replace(&mut reader.source, Source::Made);
    for (guards, value) in [(positive, left), (n.negated(), a.clone())] {
        let difference = Form::unknown(r).plus(&value.negated());
        let mut guards = vec![guards];
        guards.extend(guard(a.clone()));
        reader.say(Said::Guarded(Guarded {
            guards,
            terms: vec![difference.negated(), difference],
        }));
    }
    reader.source = source;
    single(r)
}

/// `quotient_count(a, d, q, u)` or, with `count` false,
/// `remainder_count(a, d, u)`: where `u <= d` is known, `q + (a + d - u) /
/// (d + 1)` and `d - (a + d - u) % (d + 1)`; on closed numbers what they
/// compute. None for any other.
pub(super) fn counted(reader: &mut Reader, forms: &[Form], count: bool) -> Option<Polynomial> {
    let [a, d, q, u] = forms else { return None };
    if forms.iter().all(Form::is_constant) {
        let (a, d, q, u) = (&a.constant, &d.constant, &q.constant, &u.constant);
        let one = Integer::ONE;
        let step = d.plus(&one);
        let (wraps, left) = if a <= u {
            (Integer::ZERO, u.minus(a))
        } else {
            let (times, rest) = a.minus(u).minus(&one).floor_divided(&step);
            (times.plus(&one), d.minus(&rest))
        };
        return Some(constant(if count { q.plus(&wraps) } else { left }));
    }
    let room = d.plus(&u.negated());
    if !never_negative(&room) {
        return None;
    }
    let steps = a.plus(&room);
    let step = d.plus(&Form::constant(Integer::ONE));
    if count {
        let mut read = quotient(reader, steps, step);
        add(&mut read, polynomial_of(reader, q), &Integer::ONE);
        Some(read)
    } else {
        let mut read = polynomial_of(reader, d);
        add(
            &mut read,
            remainder(reader, steps, step),
            &Integer::from(-1),
        );
        Some(read)
    }
}

/// A function of the `Integer` that reads the signs of its operands: in a
/// case for each sign not known, each the polynomial its definition
/// gives of the magnitudes (`library/prelude.lus`), over the quotients,
/// remainders and truncated differences of those. One case is that
/// polynomial; several are a new integer, `u - v`, with a guarded fact
/// for each.
pub(super) fn by_signs(reader: &mut Reader, function: Operation, x: Form, y: Form) -> Polynomial {
    let signed = |form: &Form| -> Vec<(bool, Option<Form>)> {
        if never_negative(form) {
            vec![(true, None)]
        } else if always_negative(form) {
            vec![(false, None)]
        } else {
            vec![(true, Some(form.clone())), (false, Some(negation(form)))]
        }
    };
    let natural_second = matches!(function, Operation::FlooredQuotient | Operation::Modulo);
    let first = signed(&x);
    let second = if natural_second {
        vec![(true, None)]
    } else {
        signed(&y)
    };
    let minus_one = Form::constant(Integer::from(-1));
    let mut cases = Vec::with_capacity(first.len() * second.len());
    for (x_above, x_guard) in &first {
        for (y_above, y_guard) in &second {
            let magnitude = |form: &Form, above: bool| {
                if above { form.clone() } else { form.negated() }
            };
            // `p` of `.Negative(p)`: `-1 - x`.
            let below = |form: &Form| minus_one.plus(&form.negated());
            let (a, n) = (magnitude(&x, *x_above), magnitude(&y, *y_above));
            let read = match function {
                Operation::Quotient => {
                    let mut read = Polynomial::default();
                    let sign = if x_above == y_above { 1 } else { -1 };
                    add(&mut read, quotient(reader, a, n), &Integer::from(sign));
                    read
                }
                Operation::Remainder => {
                    let mut read = Polynomial::default();
                    let sign = if *x_above { 1 } else { -1 };
                    add(&mut read, remainder(reader, a, n), &Integer::from(sign));
                    read
                }
                Operation::FlooredQuotient if *x_above => quotient(reader, x.clone(), y.clone()),
                Operation::FlooredQuotient => {
                    let mut read = constant(Integer::from(-1));
                    add(
                        &mut read,
                        quotient(reader, below(&x), y.clone()),
                        &Integer::from(-1),
                    );
                    read
                }
                Operation::Modulo if *x_above => remainder(reader, x.clone(), y.clone()),
                Operation::Modulo => {
                    let last = truncated_of(reader, y.clone(), Form::constant(Integer::ONE));
                    let left = remainder(reader, below(&x), y.clone());
                    let left = reader.form(left);
                    {
                        let difference = truncated_of(reader, last, left);
                        polynomial_of(reader, &difference)
                    }
                }
                Operation::Minimum | Operation::Maximum => {
                    let least = function == Operation::Minimum;
                    match (*x_above, *y_above) {
                        (true, false) => polynomial_of(reader, if least { &y } else { &x }),
                        (false, true) => polynomial_of(reader, if least { &x } else { &y }),
                        // Of two naturals: the minimum `a - (a - b)` and
                        // the maximum `b + (a - b)`, truncated.
                        (true, true) => {
                            let extreme = natural_extreme(reader, least, x.clone(), y.clone());
                            polynomial_of(reader, &extreme)
                        }
                        // Of two below zero the lesser has the greater
                        // `p`: `.Negative` of the other extreme.
                        (false, false) => {
                            let p = natural_extreme(reader, !least, below(&x), below(&y));
                            polynomial_of(reader, &minus_one.plus(&p.negated()))
                        }
                    }
                }
                Operation::Sum
                | Operation::Difference
                | Operation::SignedDifference { .. }
                | Operation::Negation
                | Operation::Product { .. }
                | Operation::Half
                | Operation::Inverse
                | Operation::PowerOfTwo { .. }
                | Operation::QuotientCount
                | Operation::RemainderCount
                | Operation::LessOrEqual { .. }
                | Operation::Less => Polynomial::default(),
            };
            let guards: Vec<Form> = x_guard.iter().chain(y_guard).cloned().collect();
            cases.push((guards, read));
        }
    }
    if let [(_, read)] = cases.as_slice() {
        return read.clone();
    }
    let key = (cases_tag(function), vec![x, y]);
    let above = match reader.made.get(&key) {
        Some(above) => *above,
        None => {
            let above = reader.new_unknown(StandsFor::Made);
            reader.new_unknown(StandsFor::Made);
            reader.made.insert(key, above);
            let value = Form::of(
                Integer::ZERO,
                vec![(above, Integer::ONE), (above + 1, Integer::from(-1))],
            );
            let source = std::mem::replace(&mut reader.source, Source::Made);
            for (guards, read) in cases {
                let difference = value.plus(&reader.form(read).negated());
                reader.say(Said::Guarded(Guarded {
                    guards,
                    terms: vec![difference.negated(), difference],
                }));
            }
            reader.source = source;
            above
        }
    };
    let mut read = single(above);
    add(&mut read, single(above + 1), &Integer::from(-1));
    read
}

/// `natural_minimum(a, b)`, `a - (a - b)`, or `natural_maximum(a, b)`,
/// `b + (a - b)`, as their definitions read.
pub(super) fn natural_extreme(reader: &mut Reader, least: bool, a: Form, b: Form) -> Form {
    let over = truncated_of(reader, a.clone(), b.clone());
    if least {
        truncated_of(reader, a, over)
    } else {
        b.plus(&over)
    }
}
