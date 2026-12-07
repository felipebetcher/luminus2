//! The cut of a point that is not whole, where branch and bound would
//! walk: cuts from proofs (Dillig, Dillig and Aiken, "Cuts from Proofs: A
//! Complete and Practical Technique for Solving Linear Inequalities over
//! Integers", CAV 2009,
//! <https://theory.stanford.edu/~aiken/publications/papers/cav09.pdf>),
//! as Z3 makes it (`src/math/lp/hnf_cutter.cpp`, the convention of its
//! `hnf.h`, and the proof it records: a sum, then a rounding).
//!
//! The bounds in force that the values found meet exactly are the
//! defining constraints of the point, `A·x <= b` with `A·x = b` there.
//! Where the point is not whole and is a vertex, those equations have no
//! whole solution, and their Hermite normal form says so: with
//! `A·U = [H | 0]`, `U` unimodular and `H` lower triangular, each entry
//! under the diagonal in `(-h_ii, 0]`, `H⁻¹·A` is whole and some entry of
//! `H⁻¹·b` is not (Lemma 2). Its row `m = e_i·H⁻¹` is at least zero, since
//! no entry under the diagonal is above zero, so `t = m·A` is a whole form
//! and `t·x <= m·b` a sum of the defining facts: `t·x <= ⌊m·b⌋` is that
//! sum made whole, a cut of Chvátal and Gomory that the values found
//! break. Where the point is no vertex, or its equations have a whole
//! solution, there is no cut, and the splits of `search.rs` go on, as the
//! paper's case 1 goes on with branch and bound.
//!
//! In the certificate the cut is an `Add` of the defining facts, each
//! times `D·m_j`, `D` the least common denominator of `m`, then a
//! `Divide` of the sum by `D`. The rules check the sum and the division,
//! and repeat no search.
//!
//! When a cut is made, and why the search still ends, is `search.rs`'s.
//! A proof whose form the path already cut on is passed over for the
//! next row: the same form cut again walks its range as a split does.
//!
//! Time: O(r · n² steps of Euclid) for the Hermite form of the `r`
//! defining constraints, `n` the unknowns; O(i²) operations on rationals
//! for the row `i` of `H⁻¹`, read for each `i` until one gives a cut, so
//! O(r³) at most; and O(r · n) for the form. Space: the `r × n` matrix.

use luminus_structures::{Integer, Rational};

use crate::simplex::{Bounded, Reason};

/// A cut of the values found: `t·x <= at`, the sum of the facts of
/// `parts`, each times its multiplier, divided by `by`.
pub(crate) struct Cut {
    /// The fact of each defining bound read, and its multiplier above
    /// zero: the fact is `u - f >= 0` of an upper bound and `f - l >= 0`
    /// of a lower one.
    pub(crate) parts: Vec<(Reason, Integer)>,
    pub(crate) by: Integer,
    /// `t`, whole.
    pub(crate) terms: Vec<(u32, Integer)>,
    pub(crate) at: Integer,
}

impl Cut {
    /// `t` with its gcd taken out, its sign kept: the side it bounds.
    pub(crate) fn normal(&self) -> Vec<(u32, Integer)> {
        let common = self
            .terms
            .iter()
            .fold(Integer::ZERO, |common, (_, coefficient)| {
                common.gcd(coefficient)
            });
        self.terms
            .iter()
            .map(|(unknown, coefficient)| (*unknown, coefficient.floor_divided(&common).0))
            .collect()
    }
}

/// A defining bound: its row of `A·x <= b`, and its fact.
struct Defining<'b> {
    row: Vec<Integer>,
    bound: Integer,
    reason: &'b Reason,
}

/// The cut the defining bounds of `point` give, none where their
/// equations have a whole solution. A proof whose form, its gcd taken
/// out, `fresh` refuses is passed over for the next.
pub(crate) fn defining_cut(
    unknowns: u32,
    bounds: &[Bounded],
    point: &[Rational],
    fresh: impl Fn(&[(u32, Integer)]) -> bool,
) -> Option<Cut> {
    let n = unknowns as usize;
    let mut defining = Vec::new();
    for bounded in bounds {
        let value = value_at(&bounded.form, point);
        // An equality in force is one row: its upper bound.
        if let Some(upper) = &bounded.upper
            && upper.value == value
        {
            defining.push(Defining {
                row: dense(&bounded.form, n, false),
                bound: upper.value.floor(),
                reason: &upper.reason,
            });
        } else if let Some(lower) = &bounded.lower
            && lower.value == value
        {
            defining.push(Defining {
                row: dense(&bounded.form, n, true),
                bound: lower.value.floor().negated(),
                reason: &lower.reason,
            });
        }
    }
    let (basis, hermite) = lower_hermite(&defining, n);
    (0..basis.len())
        .filter_map(|i| cut_of_row(&defining, &basis, &hermite, i))
        .find(|cut| fresh(&cut.normal()))
}

/// The cut of the row `i` of `H⁻¹`, none where `(H⁻¹·b)_i` is whole.
fn cut_of_row(
    defining: &[Defining<'_>],
    basis: &[usize],
    hermite: &[Vec<Integer>],
    i: usize,
) -> Option<Cut> {
    let multipliers = row_of_inverse(hermite, i);
    let mut value = Rational::ZERO;
    for (multiplier, &row) in multipliers.iter().zip(basis) {
        value = value.plus(&multiplier.times(&Rational::whole(defining[row].bound.clone())));
    }
    if value.is_whole() {
        return None;
    }
    // `D`, and the multipliers made whole by it.
    let mut by = Integer::ONE;
    for multiplier in &multipliers {
        let denominator = multiplier.denominator();
        by = by.times(&denominator.floor_divided(&by.gcd(denominator)).0);
    }
    let whole: Vec<Integer> = multipliers
        .iter()
        .map(|multiplier| {
            multiplier
                .numerator()
                .times(&by.floor_divided(multiplier.denominator()).0)
        })
        .collect();
    // `D·t = Σ D·m_j·A_j`, which `D` divides since `H⁻¹·A` is whole.
    let n = defining[basis[0]].row.len();
    let mut sum = vec![Integer::ZERO; n];
    for (weight, &row) in whole.iter().zip(basis) {
        if weight.is_zero() {
            continue;
        }
        for (entry, coefficient) in sum.iter_mut().zip(&defining[row].row) {
            *entry = entry.plus(&weight.times(coefficient));
        }
    }
    let mut terms = Vec::new();
    for (unknown, entry) in sum.iter().enumerate() {
        if !entry.is_zero() {
            terms.push((unknown as u32, entry.floor_divided(&by).0));
        }
    }
    let parts = whole
        .into_iter()
        .zip(basis)
        .filter(|(weight, _)| !weight.is_zero())
        .map(|(weight, &row)| (defining[row].reason.clone(), weight))
        .collect();
    Some(Cut {
        parts,
        by,
        terms,
        at: value.floor(),
    })
}

/// The form of a defining bound, read at the values found.
fn value_at(terms: &[(u32, Integer)], point: &[Rational]) -> Rational {
    let mut sum = Rational::ZERO;
    for (unknown, coefficient) in terms {
        sum = sum.plus(&Rational::whole(coefficient.clone()).times(&point[*unknown as usize]));
    }
    sum
}

/// The whole terms of a form as a dense row, negated where `negated`.
fn dense(terms: &[(u32, Integer)], n: usize, negated: bool) -> Vec<Integer> {
    let mut row = vec![Integer::ZERO; n];
    for (unknown, coefficient) in terms {
        row[*unknown as usize] = if negated {
            coefficient.negated()
        } else {
            coefficient.clone()
        };
    }
    row
}

/// The rows of the defining bounds that are independent, in order, and
/// the Hermite normal form `H` of those rows, `r × r`: Euclid's
/// algorithm on the columns of each row in turn, a row left with no
/// entry past the pivots being in the span of those before it; then each
/// entry under the diagonal brought into `(-h_ii, 0]` by the column of
/// its row's pivot (Dillig, Dillig and Aiken, Definition 5).
/// O(r · n² steps of Euclid).
fn lower_hermite(defining: &[Defining<'_>], n: usize) -> (Vec<usize>, Vec<Vec<Integer>>) {
    let mut b: Vec<Vec<Integer>> = defining.iter().map(|bound| bound.row.clone()).collect();
    let mut basis = Vec::new();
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
                for line in &mut b {
                    line.swap(least, pivot);
                }
                if b[row][pivot].is_negative() {
                    for line in &mut b {
                        line[pivot] = line[pivot].negated();
                    }
                }
                basis.push(row);
                pivot += 1;
                break;
            }
            let by = b[row][least].clone();
            for &column in &live {
                if column == least {
                    continue;
                }
                let q = b[row][column].floor_divided(&by.absolute()).0;
                let q = if by.is_negative() { q.negated() } else { q };
                for line in &mut b {
                    line[column] = line[column].minus(&q.times(&line[least]));
                }
            }
        }
    }
    let mut hermite: Vec<Vec<Integer>> =
        basis.iter().map(|&row| b[row][..pivot].to_vec()).collect();
    for i in 0..hermite.len() {
        let diagonal = hermite[i][i].clone();
        for j in 0..i {
            // `h_ij - q·h_ii` in `(-h_ii, 0]`.
            let q = hermite[i][j].ceiling_divided(&diagonal);
            if q.is_zero() {
                continue;
            }
            for line in hermite.iter_mut().skip(i) {
                line[j] = line[j].minus(&q.times(&line[i]));
            }
        }
    }
    (basis, hermite)
}

/// `e_i·H⁻¹` of a lower triangular `H` with a positive diagonal: from
/// `m·H = e_i`, `m_i = 1/h_ii` and each `m_k` below from the ones above.
/// Every entry is at least zero where those of `H` under the diagonal are
/// at most zero. O(i²).
fn row_of_inverse(hermite: &[Vec<Integer>], i: usize) -> Vec<Rational> {
    let mut row = vec![Rational::ZERO; hermite.len()];
    row[i] = Rational::new(Integer::ONE, hermite[i][i].clone());
    for k in (0..i).rev() {
        let mut sum = Rational::ZERO;
        for l in k + 1..=i {
            sum = sum.plus(&Rational::whole(hermite[l][k].clone()).times(&row[l]));
        }
        row[k] = sum
            .negated()
            .divided(&Rational::whole(hermite[k][k].clone()));
    }
    row
}
