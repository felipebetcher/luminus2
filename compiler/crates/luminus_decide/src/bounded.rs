//! Where branch and bound splits so that it ends, and the whole point it
//! finds where it needs no split: Bromberger's reduction of an unbounded
//! problem to a bounded one ("A Reduction from Unbounded Linear Mixed
//! Arithmetic Problems into Bounded Problems", IJCAR 2018,
//! <https://arxiv.org/abs/1804.07703>).
//!
//! Branch and bound on the unknowns does not end where the facts are
//! unbounded with no whole point: `-3x + 2y + z >= 1`, `y - z >= 0` and
//! `2x - 3y + z >= -1` hold along `(t, t + 0.4, t + 0.3)` for every `t`,
//! each split cuts a bounded slab, and the ray stays in some leaf. The
//! reduction splits only on directions the facts bound.
//!
//! - **The bounded directions.** A form `h` is bounded on the facts
//!   `A·x >= b` exactly when `A·d >= 0` gives `h·d = 0` (Lemma 19): the
//!   bounded forms are the span of the implicit equalities of the
//!   recession cone. They are found by asking the cone, on a tableau of
//!   its own, for a direction strictly inside the facts not yet shown to
//!   be equalities; each answer shows some are not, and where there is
//!   none, those left are.
//! - **Whole directions.** The column Hermite form of the bounded facts,
//!   `B·U = [H | 0]` with `U` unimodular, gives whole coordinates `y =
//!   U⁻¹·x`, a whole `x` exactly a whole `y`, of which the first `r`
//!   span the bounded forms (Section 3). Their row Hermite form is one
//!   basis for one span, so a path, whose span only grows, splits on
//!   finitely many directions, each bounded: the tree is finite
//!   (Corollary 9).
//! - **The point.** Where those `r` coordinates are whole at the values
//!   found, the facts have a whole point (Lemma 22): what is left is
//!   unbounded in every direction. A direction `D` strictly inside every
//!   fact that is no equality of the cone, the sum of the directions the
//!   cone gave, moves no bounded coordinate. Going along it far enough
//!   that rounding the other coordinates to the nearest whole breaks no
//!   fact gives the point: the unit cube test, with the cube's room
//!   found along `D` and no program to solve.
//!
//! - **The equalities first.** The facts in force whose two bounds are
//!   one value fix the whole coordinates of their span (the same column
//!   Hermite form): where one is not whole at the values found, they have
//!   no whole solution, and the split on it is refuted on both sides by
//!   the equalities. This is the test of a linear Diophantine system that
//!   the omega test runs first (Pugh, "The Omega Test", 1991) and that
//!   Griggio's solver for SMT(LA(Z)) runs before cuts (JSAT 2012): branch
//!   and bound alone splits once for each whole value in the range,
//!   `8q = 2p + 1` over the 2^64 of an address.
//!
//! A split is a `Split` of the certificate on a whole form, so the kernel
//! checks nothing new.
//!
//! Time: at a node whose values are not whole, O(n² · the equalities)
//! for their Hermite form, then one check of the cone's
//! tableau for each round that finds facts no equality, at most one for
//! each bound in force; then O(n² · the bounded facts) operations for
//! the Hermite forms, `n` the unknowns, and O(n² · the bounds) for the
//! point. Space: two `n × n` matrices.

use luminus_structures::{Integer, Rational};
use luminus_terms::arithmetic::{FactRef, Form};

use crate::simplex::{Bounded, Checked, Tableau};

/// What the reduction gives at values that are not whole.
pub(crate) enum Reduced {
    /// Split on `form <= at` and `form >= at + 1`: a bounded whole form
    /// whose value is not whole.
    Split(Form, Integer),
    /// A whole point of the facts in force.
    Point(Vec<Integer>),
    /// The cone's tableau passed what the search may spend.
    Stopped,
}

/// The split on the first whole form of a basis whose value is not
/// whole; none where each is.
fn not_whole(basis: &[Vec<Integer>], point: &[Rational]) -> Option<Reduced> {
    for row in basis {
        let value = dense_at(row, point);
        if !value.is_whole() {
            let terms = row
                .iter()
                .enumerate()
                .filter(|(_, coefficient)| !coefficient.is_zero())
                .map(|(unknown, coefficient)| (unknown as u32, coefficient.clone()))
                .collect();
            return Some(Reduced::Split(
                Form::of(Integer::ZERO, terms),
                value.floor(),
            ));
        }
    }
    None
}

/// A fact in force: `sign·form·x` at least its bound, which no step
/// here reads.
struct Row {
    form: Vec<(u32, Integer)>,
    sign: Integer,
}

impl Row {
    /// `sign·form`, the side of the row a direction of the cone keeps at
    /// least zero.
    fn signed(&self) -> Vec<(u32, Integer)> {
        self.form
            .iter()
            .map(|(unknown, coefficient)| (*unknown, coefficient.times(&self.sign)))
            .collect()
    }
}

/// The value of whole terms at rational values.
fn at(terms: &[(u32, Integer)], values: &[Rational]) -> Rational {
    let mut sum = Rational::ZERO;
    for (unknown, coefficient) in terms {
        sum = sum.plus(&Rational::whole(coefficient.clone()).times(&values[*unknown as usize]));
    }
    sum
}

/// The value of a dense whole row at rational values.
fn dense_at(row: &[Integer], values: &[Rational]) -> Rational {
    let mut sum = Rational::ZERO;
    for (coefficient, value) in row.iter().zip(values) {
        if !coefficient.is_zero() {
            sum = sum.plus(&Rational::whole(coefficient.clone()).times(value));
        }
    }
    sum
}

/// Splits on a bounded direction whose value is not whole, or gives a
/// whole point of the facts in force, `point` being values that meet
/// them. `budget` is the operations the cone's tableau may make, and `spent` is
/// told what it did.
pub(crate) fn reduced(
    unknowns: u32,
    rational: &[bool],
    bounds: &[Bounded],
    point: &[Rational],
    budget: u64,
    spent: &mut u64,
) -> Reduced {
    let n = unknowns as usize;
    // The equalities in force first: where they have no whole solution, a
    // whole form they fix at a value that is not whole is a split both of
    // whose sides they refute at once. Branch and bound would split on
    // one unknown at a time, as many times as its range is wide:
    // `8q = 2p + 1` over the range of an address.
    let fixed: Vec<Vec<Integer>> = bounds
        .iter()
        .filter(|bounded| bounded.fixed)
        .map(|bounded| dense(&bounded.form, n))
        .collect();
    if !fixed.is_empty() {
        let Columns { rank, inverse, .. } = columns(&fixed, n);
        if let Some(split) = not_whole(&row_hermite(inverse[..rank].to_vec()), point) {
            return split;
        }
    }
    let mut rows = Vec::new();
    for bounded in bounds {
        if bounded.lower {
            rows.push(Row {
                form: bounded.form.clone(),
                sign: Integer::ONE,
            });
        }
        if bounded.upper {
            rows.push(Row {
                form: bounded.form.clone(),
                sign: Integer::from(-1),
            });
        }
    }
    let Some((equalities, inside)) = cone(unknowns, rational, &rows, budget, spent) else {
        return Reduced::Stopped;
    };
    let bounded: Vec<Vec<Integer>> = rows
        .iter()
        .zip(&equalities)
        .filter(|(_, equality)| **equality)
        .map(|(row, _)| dense(&row.form, n))
        .collect();
    let Columns { rank, u, inverse } = columns(&bounded, n);
    // The bounded coordinates in one basis for their span.
    if let Some(split) = not_whole(&row_hermite(inverse[..rank].to_vec()), point) {
        return split;
    }
    Reduced::Point(whole_point(
        &rows,
        &equalities,
        &inside,
        rank,
        &u,
        &inverse,
        point,
    ))
}

/// Which rows are equalities of the recession cone, and a direction of
/// the cone strictly inside every other. None where the tableau spent
/// its budget.
fn cone(
    unknowns: u32,
    rational: &[bool],
    rows: &[Row],
    budget: u64,
    spent: &mut u64,
) -> Option<(Vec<bool>, Vec<Rational>)> {
    let mut tableau = Tableau::new(unknowns, rational);
    // The reason a bound of the cone names is never read.
    let reason = FactRef::Problem(0);
    for row in rows {
        // A cone holds zero, so no row of it conflicts.
        let _ = tableau.assert(&Form::of(Integer::ZERO, row.signed()), reason, false, false);
    }
    let mut equalities = vec![true; rows.len()];
    let mut inside = vec![Rational::ZERO; unknowns as usize];
    loop {
        let open: Vec<usize> = (0..rows.len()).filter(|&row| equalities[row]).collect();
        if open.is_empty() {
            break;
        }
        // A direction with the sum of the rows left at least one.
        let mut sum = Vec::new();
        for &row in &open {
            sum.extend(rows[row].signed());
        }
        let mark = tableau.mark();
        let conflict = tableau.assert(&Form::of(Integer::from(-1), sum), reason, false, false);
        let checked = match conflict {
            Some(_) => Checked::Conflict(Vec::new()),
            None => tableau.check(budget.saturating_sub(*spent)),
        };
        *spent += std::mem::take(&mut tableau.operations);
        match checked {
            Checked::Stopped => return None,
            // No direction: the rows left are equalities of the cone.
            Checked::Conflict(_) => break,
            Checked::Holds => {
                let direction: Vec<Rational> = (0..unknowns)
                    .map(|unknown| tableau.value(unknown).clone())
                    .collect();
                for &row in &open {
                    if !at(&rows[row].signed(), &direction).is_zero() {
                        equalities[row] = false;
                    }
                }
                for (sum, value) in inside.iter_mut().zip(&direction) {
                    *sum = sum.plus(value);
                }
            }
        }
        tableau.back_to(mark);
    }
    Some((equalities, inside))
}

/// The `q` that leaves `a - q·by` in `[0, |by|)`, `by` not zero.
fn quotient(a: &Integer, by: &Integer) -> Integer {
    let q = a.floor_divided(&by.absolute()).0;
    if by.is_negative() { q.negated() } else { q }
}

fn dense(terms: &[(u32, Integer)], n: usize) -> Vec<Integer> {
    let mut row = vec![Integer::ZERO; n];
    for (unknown, coefficient) in terms {
        row[*unknown as usize] = coefficient.clone();
    }
    row
}

/// The column Hermite form of the bounded rows: `B·U = [H | 0]`, `H` of
/// `rank` columns, and `U⁻¹`, kept by the inverse of each column step.
struct Columns {
    rank: usize,
    u: Vec<Vec<Integer>>,
    inverse: Vec<Vec<Integer>>,
}

fn identity(n: usize) -> Vec<Vec<Integer>> {
    (0..n)
        .map(|row| {
            (0..n)
                .map(|column| {
                    if row == column {
                        Integer::ONE
                    } else {
                        Integer::ZERO
                    }
                })
                .collect()
        })
        .collect()
}

/// Euclid's algorithm on the columns of each row in turn. A column step
/// `column_a -= q·column_b` of `B` and `U` is `row_b += q·row_a` of
/// `U⁻¹`, a swap of two columns a swap of two rows, and a negation the
/// same. O(the rows times n² steps of Euclid).
fn columns(rows: &[Vec<Integer>], n: usize) -> Columns {
    let mut b: Vec<Vec<Integer>> = rows.to_vec();
    let mut u = identity(n);
    let mut inverse = identity(n);
    let mut pivot = 0;
    for row in 0..b.len() {
        loop {
            let live: Vec<usize> = (pivot..n)
                .filter(|&column| !b[row][column].is_zero())
                .collect();
            let Some(&least) = live
                .iter()
                .min_by(|&&one, &&other| b[row][one].absolute().cmp(&b[row][other].absolute()))
            else {
                break;
            };
            if live.len() == 1 {
                swap_columns(&mut b, &mut u, &mut inverse, least, pivot);
                if b[row][pivot].is_negative() {
                    for matrix in [&mut b, &mut u] {
                        for line in matrix.iter_mut() {
                            line[pivot] = line[pivot].negated();
                        }
                    }
                    for value in &mut inverse[pivot] {
                        *value = value.negated();
                    }
                }
                pivot += 1;
                break;
            }
            let by = b[row][least].clone();
            for &column in &live {
                if column == least {
                    continue;
                }
                let q = quotient(&b[row][column], &by);
                for matrix in [&mut b, &mut u] {
                    for line in matrix.iter_mut() {
                        line[column] = line[column].minus(&q.times(&line[least]));
                    }
                }
                let added: Vec<Integer> = inverse[column]
                    .iter()
                    .map(|value| value.times(&q))
                    .collect();
                for (value, add) in inverse[least].iter_mut().zip(added) {
                    *value = value.plus(&add);
                }
            }
        }
    }
    Columns {
        rank: pivot,
        u,
        inverse,
    }
}

fn swap_columns(
    b: &mut [Vec<Integer>],
    u: &mut [Vec<Integer>],
    inverse: &mut [Vec<Integer>],
    one: usize,
    other: usize,
) {
    if one == other {
        return;
    }
    for line in b.iter_mut().chain(u.iter_mut()) {
        line.swap(one, other);
    }
    inverse.swap(one, other);
}

/// The row Hermite form of whole rows of full rank: echelon, each pivot
/// above zero and each entry above a pivot below it and at least zero.
/// One basis for the lattice the rows span. O(rows² · n steps of
/// Euclid).
fn row_hermite(mut rows: Vec<Vec<Integer>>) -> Vec<Vec<Integer>> {
    let n = rows.first().map_or(0, Vec::len);
    let mut pivot = 0;
    for column in 0..n {
        if pivot == rows.len() {
            break;
        }
        loop {
            let live: Vec<usize> = (pivot..rows.len())
                .filter(|&row| !rows[row][column].is_zero())
                .collect();
            let Some(&least) = live.iter().min_by(|&&one, &&other| {
                rows[one][column]
                    .absolute()
                    .cmp(&rows[other][column].absolute())
            }) else {
                break;
            };
            if live.len() == 1 {
                rows.swap(least, pivot);
                if rows[pivot][column].is_negative() {
                    for value in &mut rows[pivot] {
                        *value = value.negated();
                    }
                }
                let by = rows[pivot][column].clone();
                for above in 0..pivot {
                    let q = quotient(&rows[above][column], &by);
                    if q.is_zero() {
                        continue;
                    }
                    let subtracted: Vec<Integer> =
                        rows[pivot].iter().map(|value| value.times(&q)).collect();
                    for (value, minus) in rows[above].iter_mut().zip(subtracted) {
                        *value = value.minus(&minus);
                    }
                }
                pivot += 1;
                break;
            }
            let by = rows[least][column].clone();
            for &row in &live {
                if row == least {
                    continue;
                }
                let q = quotient(&rows[row][column], &by);
                let subtracted: Vec<Integer> =
                    rows[least].iter().map(|value| value.times(&q)).collect();
                for (value, minus) in rows[row].iter_mut().zip(subtracted) {
                    *value = value.minus(&minus);
                }
            }
        }
    }
    rows
}

/// The whole point near `point` where the bounded coordinates are whole:
/// `x = U·y`, `y` the bounded coordinates of `point` and the others
/// those of `point + t·D` rounded, `t` far enough along `D` that the
/// rounding, at most a half in each, breaks no row.
fn whole_point(
    rows: &[Row],
    equalities: &[bool],
    inside: &[Rational],
    rank: usize,
    u: &[Vec<Integer>],
    inverse: &[Vec<Integer>],
    point: &[Rational],
) -> Vec<Integer> {
    let n = point.len();
    // `D` made whole.
    let mut scale = Integer::ONE;
    for value in inside {
        let denominator = value.denominator();
        scale = scale.times(&denominator.floor_divided(&scale.gcd(denominator)).0);
    }
    let direction: Vec<Rational> = inside
        .iter()
        .map(|value| value.times(&Rational::whole(scale.clone())))
        .collect();
    let mut far = Integer::ZERO;
    for (row, equality) in rows.iter().zip(equalities) {
        if *equality {
            continue;
        }
        let gained = at(&row.signed(), &direction);
        let dense_row = dense(&row.form, n);
        // ‖row·U‖₁ over the coordinates that are rounded.
        let mut spread = Integer::ZERO;
        for column in rank..n {
            let mut entry = Integer::ZERO;
            for (coefficient, line) in dense_row.iter().zip(u) {
                if !coefficient.is_zero() {
                    entry = entry.plus(&coefficient.times(&line[column]));
                }
            }
            spread = spread.plus(&entry.absolute());
        }
        let needed = Rational::new(spread, Integer::from(2))
            .divided(&gained)
            .ceiling();
        if needed > far {
            far = needed;
        }
    }
    let moved: Vec<Rational> = point
        .iter()
        .zip(&direction)
        .map(|(value, along)| value.plus(&along.times(&Rational::whole(far.clone()))))
        .collect();
    let half = Rational::new(Integer::ONE, Integer::from(2));
    let y: Vec<Integer> = (0..n)
        .map(|coordinate| {
            if coordinate < rank {
                dense_at(&inverse[coordinate], point).floor()
            } else {
                dense_at(&inverse[coordinate], &moved).plus(&half).floor()
            }
        })
        .collect();
    (0..n)
        .map(|unknown| {
            let mut sum = Integer::ZERO;
            for (entry, coordinate) in u[unknown].iter().zip(&y) {
                if !entry.is_zero() {
                    sum = sum.plus(&entry.times(coordinate));
                }
            }
            sum
        })
        .collect()
}
