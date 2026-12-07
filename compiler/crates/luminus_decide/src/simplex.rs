//! The general simplex of Dutertre and de Moura ("A Fast
//! Linear-Arithmetic Solver for DPLL(T)", CAV 2006), over the rationals,
//! with bounds that are asserted and taken back.
//!
//! Each variable is an unknown of the problem or a slack: a linear form
//! over the unknowns, its coefficients whole with no common factor and
//! the first above zero, so that `t >= 0` and `-t >= 0` bound one slack
//! from two sides. The tableau holds each basic variable as a sum of
//! nonbasic ones; it is never taken back, only the bounds are, so a
//! branch of the search that ends leaves the tableau where the next one
//! starts. A bound is whole, since every variable is: a fact `c + g·s >=
//! 0` bounds `s` by `-c/g` rounded up, which is the fact divided by `g`
//! (a `Divide` step).
//!
//! Each bound keeps the fact it came from. Where `check` finds a basic
//! variable out of its bounds with no nonbasic variable that can move it,
//! its row is the conflict: the bound it breaks and the bounds of the
//! variables of its row, each times its coefficient, sum to a constant
//! below zero, which is a Farkas combination of those facts.
//!
//! Time: a pivot is O(the terms of each row that holds the entering
//! variable, and the terms of its own row for each), each an operation
//! on rationals: a row added to is read once into the place of each of
//! its terms (`Tableau::places`), so each term added finds its own in
//! one look; `check` makes pivots by Bland's rule, which ends. A new
//! slack's row is made the same way. Space: the tableau, a row for each
//! basic variable, and one place for each variable.

use luminus_structures::Map;
use luminus_structures::{Integer, Rational};
use luminus_terms::arithmetic::{FactRef, Form};

/// Where a bound comes from: a fact equal to `x - bound` for a lower
/// bound and `bound - x` for an upper one, written as the fact named, or
/// that fact divided by an integer above one. Of the integer sort the
/// division rounds, a `Divide` of the certificate; of the rational sort it
/// is exact, and the fact's multiplier in a sum is divided instead.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Reason {
    pub(crate) fact: FactRef,
    pub(crate) divided_by: Option<Integer>,
    pub(crate) rational: bool,
}

/// A number of the rationals with an infinitesimal: `real + delta·δ`, `δ`
/// above zero and below every rational that matters, so a strict bound
/// is a bound (Dutertre and de Moura 2006). Ordered by `real`, then by
/// `delta`.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Delta {
    real: Rational,
    delta: Rational,
}

impl Delta {
    const ZERO: Self = Self {
        real: Rational::ZERO,
        delta: Rational::ZERO,
    };

    fn of(real: Rational) -> Self {
        Self {
            real,
            delta: Rational::ZERO,
        }
    }

    fn plus(&self, other: &Self) -> Self {
        Self {
            real: self.real.plus(&other.real),
            delta: self.delta.plus(&other.delta),
        }
    }

    fn minus(&self, other: &Self) -> Self {
        Self {
            real: self.real.minus(&other.real),
            delta: self.delta.minus(&other.delta),
        }
    }

    fn times(&self, by: &Rational) -> Self {
        Self {
            real: self.real.times(by),
            delta: self.delta.times(by),
        }
    }

    fn divided(&self, by: &Rational) -> Self {
        Self {
            real: self.real.divided(by),
            delta: self.delta.divided(by),
        }
    }
}

impl Ord for Delta {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.real
            .cmp(&other.real)
            .then_with(|| self.delta.cmp(&other.delta))
    }
}

impl PartialOrd for Delta {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Debug)]
struct Bound {
    value: Delta,
    reason: Reason,
}

/// A variable with a bound in force: its form over the unknowns, whole
/// coefficients with no common factor, each of its bounds that is, and
/// whether the two are one value: an equality in force. A bound of the
/// integer sort is whole.
pub(crate) struct Bounded {
    pub(crate) form: Vec<(u32, Integer)>,
    pub(crate) lower: Option<Side>,
    pub(crate) upper: Option<Side>,
    pub(crate) fixed: bool,
}

/// A bound in force: the real part of its value, and the fact it comes
/// from.
pub(crate) struct Side {
    pub(crate) value: Rational,
    pub(crate) reason: Reason,
}

/// A bound set, and the one it replaced.
struct Trail {
    variable: usize,
    lower: bool,
    before: Option<Bound>,
}

/// A row: a basic variable as a sum of nonbasic ones.
#[derive(Clone, Debug)]
struct Row {
    basic: usize,
    terms: Vec<(usize, Rational)>,
}

/// What `check` found.
pub(crate) enum Checked {
    /// The bounds hold at the values of the variables.
    Holds,
    /// They do not hold together: each reason with its multiplier, which
    /// sum to a fact with no unknown below zero.
    Conflict(Vec<(Reason, Rational)>),
    /// The operations passed what the search may spend.
    Stopped,
}

pub(crate) struct Tableau {
    slacks: Map<Vec<(u32, Integer)>, usize>,
    /// The form of each slack, by its variable less the unknowns.
    slack_forms: Vec<Vec<(u32, Integer)>>,
    unknowns: usize,
    lower: Vec<Option<Bound>>,
    upper: Vec<Option<Bound>>,
    values: Vec<Delta>,
    /// The row of each basic variable, by its place in `rows`.
    row_of: Vec<Option<usize>>,
    rows: Vec<Row>,
    trail: Vec<Trail>,
    /// The place of each variable among the terms of the row a pivot
    /// adds to, while it adds: none for one the row does not hold.
    places: Vec<Option<u32>>,
    /// The operations the pivots made: each row a pivot adds to costs its
    /// terms, read once into `places`, and each term added the product of
    /// the words of its two numbers. What a pivot costs grows with the
    /// numbers and the rows, so this, and not the count of pivots, is
    /// what a budget bounds.
    pub(crate) operations: u64,
}

impl Tableau {
    /// The tableau of `unknowns` unknowns, each of the integer sort at
    /// least zero; `rational` says which are of the rational sort, of
    /// either sign.
    pub(crate) fn new(unknowns: u32, rational: &[bool]) -> Self {
        let count = unknowns as usize;
        let mut tableau = Self {
            slacks: Map::default(),
            slack_forms: Vec::new(),
            unknowns: count,
            lower: vec![None; count],
            upper: vec![None; count],
            values: vec![Delta::ZERO; count],
            row_of: vec![None; count],
            rows: Vec::new(),
            trail: Vec::new(),
            places: Vec::new(),
            operations: 0,
        };
        for unknown in 0..unknowns {
            if rational.get(unknown as usize).copied().unwrap_or(false) {
                continue;
            }
            tableau.lower[unknown as usize] = Some(Bound {
                value: Delta::ZERO,
                reason: Reason {
                    fact: FactRef::NonNegative(unknown),
                    divided_by: None,
                    rational: false,
                },
            });
        }
        tableau
    }

    /// Where the bounds stand, to come back to.
    pub(crate) fn mark(&self) -> usize {
        self.trail.len()
    }

    /// Takes back every bound set since `mark`.
    pub(crate) fn back_to(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let Some(set) = self.trail.pop() else { break };
            if set.lower {
                self.lower[set.variable] = set.before;
            } else {
                self.upper[set.variable] = set.before;
            }
        }
    }

    /// The value of an unknown, its infinitesimal part left out.
    pub(crate) fn value(&self, unknown: u32) -> &Rational {
        &self.values[unknown as usize].real
    }

    /// The values of the unknowns at a rational infinitesimal small
    /// enough that every bound in force still holds: each bound that the
    /// infinitesimal parts alone keep is kept by any `δ` up to the
    /// distance of the real parts over that of the infinitesimal ones.
    /// O(the variables).
    pub(crate) fn concrete(&self) -> Vec<Rational> {
        let mut small = Rational::whole(Integer::ONE);
        for variable in 0..self.values.len() {
            let value = &self.values[variable];
            let mut keep = |below: &Delta, above: &Delta| {
                // `below <= above`, with `below.real < above.real` and
                // `below.delta > above.delta`.
                if below.real < above.real && below.delta > above.delta {
                    let room = above
                        .real
                        .minus(&below.real)
                        .divided(&below.delta.minus(&above.delta));
                    if room < small {
                        small = room;
                    }
                }
            };
            if let Some(lower) = &self.lower[variable] {
                keep(&lower.value, value);
            }
            if let Some(upper) = &self.upper[variable] {
                keep(value, &upper.value);
            }
        }
        let small = small.divided(&Rational::whole(Integer::from(2)));
        (0..self.unknowns)
            .map(|unknown| {
                let value = &self.values[unknown];
                value.real.plus(&value.delta.times(&small))
            })
            .collect()
    }

    /// The variable of the terms of a form, with the factor the form is
    /// of it: `terms = factor·variable`. None for a form with no term.
    fn variable_of(&mut self, terms: &[(u32, Integer)]) -> Option<(usize, Integer)> {
        let first = terms.first()?;
        let mut common = Integer::ZERO;
        for (_, coefficient) in terms {
            common = common.gcd(coefficient);
        }
        let factor = if first.1.is_negative() {
            common.negated()
        } else {
            common.clone()
        };
        if let [(unknown, _)] = terms {
            return Some((*unknown as usize, factor));
        }
        let normal: Vec<(u32, Integer)> = terms
            .iter()
            .map(|(unknown, coefficient)| (*unknown, coefficient.floor_divided(&common).0))
            .map(|(unknown, coefficient)| {
                if first.1.is_negative() {
                    (unknown, coefficient.negated())
                } else {
                    (unknown, coefficient)
                }
            })
            .collect();
        if let Some(variable) = self.slacks.get(&normal) {
            return Some((*variable, factor));
        }
        // A new slack, basic, its row the form over the nonbasic
        // variables.
        let variable = self.values.len();
        if self.places.len() < variable {
            self.places.resize(variable, None);
        }
        let mut row: Vec<(usize, Rational)> = Vec::new();
        let mut value = Delta::ZERO;
        for (unknown, coefficient) in &normal {
            let coefficient = Rational::whole(coefficient.clone());
            let unknown = *unknown as usize;
            value = value.plus(&self.values[unknown].times(&coefficient));
            match self.row_of[unknown] {
                Some(at) => {
                    for (other, of_other) in &self.rows[at].terms {
                        added(
                            &mut row,
                            &mut self.places,
                            *other,
                            coefficient.times(of_other),
                        );
                    }
                }
                None => added(&mut row, &mut self.places, unknown, coefficient),
            }
        }
        unplaced(&mut row, &mut self.places);
        self.slacks.insert(normal.clone(), variable);
        self.slack_forms.push(normal);
        self.lower.push(None);
        self.upper.push(None);
        self.values.push(value);
        self.row_of.push(Some(self.rows.len()));
        self.rows.push(Row {
            basic: variable,
            terms: row,
        });
        Some((variable, factor))
    }

    /// The bounds in force: for each variable that has one, its form over
    /// the unknowns and which bounds it has. These are the facts in hand,
    /// each divided by the gcd of its coefficients. O(the variables).
    pub(crate) fn bounds(&self) -> Vec<Bounded> {
        let mut found = Vec::new();
        for variable in 0..self.values.len() {
            let (lower, upper) = (&self.lower[variable], &self.upper[variable]);
            if lower.is_none() && upper.is_none() {
                continue;
            }
            let form = match variable.checked_sub(self.unknowns) {
                Some(slack) => self.slack_forms[slack].clone(),
                None => vec![(variable as u32, Integer::ONE)],
            };
            let fixed = match (lower, upper) {
                (Some(lower), Some(upper)) => lower.value == upper.value,
                _ => false,
            };
            let side = |bound: &Bound| Side {
                value: bound.value.real.clone(),
                reason: bound.reason.clone(),
            };
            found.push(Bounded {
                form,
                lower: lower.as_ref().map(side),
                upper: upper.as_ref().map(side),
                fixed,
            });
        }
        found
    }

    /// Whether an unknown has an upper bound in force.
    pub(crate) fn bounded_above(&self, unknown: u32) -> bool {
        self.upper[unknown as usize].is_some()
    }

    /// Asserts a fact, which `reason` names: a bound on the variable of
    /// its terms. A conflict with a bound already set is answered at once;
    /// any other waits for `check`. A fact with no term is answered by
    /// its constant. A fact of the integer sort bounds its variable by a
    /// whole number, rounded; one of the rational sort exactly, a strict
    /// one an infinitesimal past it.
    pub(crate) fn assert(
        &mut self,
        fact: &Form,
        reason: FactRef,
        rational: bool,
        strict: bool,
    ) -> Option<Vec<(Reason, Rational)>> {
        let Some((variable, factor)) = self.variable_of(&fact.terms) else {
            if fact.constant.is_negative() || (strict && fact.constant.is_zero()) {
                let whole = Reason {
                    fact: reason,
                    divided_by: None,
                    rational,
                };
                return Some(vec![(whole, Rational::whole(Integer::ONE))]);
            }
            return None;
        };
        // `c + factor·x >= 0`, or `> 0`.
        let divided_by = (factor.absolute() != Integer::ONE).then(|| factor.absolute());
        let reason = Reason {
            fact: reason,
            divided_by,
            rational,
        };
        let infinitesimal = |sign: i64| {
            if strict {
                Rational::whole(Integer::from(sign))
            } else {
                Rational::ZERO
            }
        };
        if factor.is_positive() {
            // `x >= ceil(-c / factor)`, or exactly `-c / factor`.
            let value = if rational {
                Delta {
                    real: Rational::new(fact.constant.negated(), factor.clone()),
                    delta: infinitesimal(1),
                }
            } else {
                Delta::of(Rational::whole(
                    fact.constant.negated().ceiling_divided(&factor),
                ))
            };
            self.set(variable, true, value, reason)
        } else {
            // `x <= floor(c / |factor|)`, or exactly `c / |factor|`.
            let value = if rational {
                Delta {
                    real: Rational::new(fact.constant.clone(), factor.absolute()),
                    delta: infinitesimal(-1),
                }
            } else {
                Delta::of(Rational::whole(
                    fact.constant.floor_divided(&factor.absolute()).0,
                ))
            };
            self.set(variable, false, value, reason)
        }
    }

    fn set(
        &mut self,
        variable: usize,
        lower: bool,
        value: Delta,
        reason: Reason,
    ) -> Option<Vec<(Reason, Rational)>> {
        let one = Rational::whole(Integer::ONE);
        if lower {
            if let Some(known) = &self.lower[variable]
                && known.value >= value
            {
                return None;
            }
            if let Some(upper) = &self.upper[variable]
                && upper.value < value
            {
                return Some(vec![(reason, one.clone()), (upper.reason.clone(), one)]);
            }
        } else {
            if let Some(known) = &self.upper[variable]
                && known.value <= value
            {
                return None;
            }
            if let Some(lower) = &self.lower[variable]
                && lower.value > value
            {
                return Some(vec![(reason, one.clone()), (lower.reason.clone(), one)]);
            }
        }
        let bound = Some(Bound {
            value: value.clone(),
            reason,
        });
        let before = if lower {
            std::mem::replace(&mut self.lower[variable], bound)
        } else {
            std::mem::replace(&mut self.upper[variable], bound)
        };
        self.trail.push(Trail {
            variable,
            lower,
            before,
        });
        if self.row_of[variable].is_none() {
            let outside = if lower {
                self.values[variable] < value
            } else {
                self.values[variable] > value
            };
            if outside {
                self.update(variable, value);
            }
        }
        None
    }

    /// Brings the values to a vertex of the bounds: each nonbasic
    /// variable strictly inside its bounds is set to one of them, its
    /// lower where it has one; each with no bound is made basic in the
    /// row of a basic variable that has one, which leaves at that bound.
    /// Whether a value moved: `check` then brings the basic variables back
    /// within their bounds, and a variable with no bound, being basic,
    /// breaks none and stays basic (Z3, `move_non_basic_columns_to_bounds`
    /// before its cuts; the artificial branches of the comment of
    /// `hnf_cutter.cpp` where the values are no vertex). O(the variables
    /// times the rows), and a pivot for each variable with no bound.
    pub(crate) fn move_to_bounds(&mut self) -> bool {
        let mut moved = false;
        for variable in 0..self.values.len() {
            if self.row_of[variable].is_some() {
                continue;
            }
            let value = &self.values[variable];
            let lower = self.lower[variable].as_ref().map(|bound| &bound.value);
            let upper = self.upper[variable].as_ref().map(|bound| &bound.value);
            if lower == Some(value) || upper == Some(value) {
                continue;
            }
            if let Some(target) = lower.or(upper).cloned() {
                self.operations += self.rows.len() as u64;
                self.update(variable, target);
                moved = true;
                continue;
            }
            // A row whose basic variable has a bound and holds this one.
            let leaving = self.rows.iter().find_map(|row| {
                let (_, coefficient) = row.terms.iter().find(|(of, _)| *of == variable)?;
                let bound = (self.lower[row.basic].as_ref()).or(self.upper[row.basic].as_ref())?;
                Some((row.basic, bound.value.clone(), coefficient.clone()))
            });
            if let Some((basic, target, coefficient)) = leaving {
                self.pivot_and_update(basic, target, variable, &coefficient);
                moved = true;
            }
        }
        moved
    }

    /// Sets a nonbasic variable to a value, and each basic one with it.
    fn update(&mut self, variable: usize, value: Delta) {
        let change = value.minus(&self.values[variable]);
        for row in &self.rows {
            if let Some((_, coefficient)) = row.terms.iter().find(|(of, _)| *of == variable) {
                self.values[row.basic] = self.values[row.basic].plus(&change.times(coefficient));
            }
        }
        self.values[variable] = value;
    }

    /// Brings every basic variable within its bounds, or finds the
    /// conflict that keeps one out. `budget` is the operations it may
    /// make.
    pub(crate) fn check(&mut self, budget: u64) -> Checked {
        loop {
            // The basic variable of least number out of its bounds.
            let mut out: Option<(usize, bool)> = None;
            for row in &self.rows {
                let variable = row.basic;
                if out.is_some_and(|(least, _)| least < variable) {
                    continue;
                }
                let value = &self.values[variable];
                if let Some(lower) = &self.lower[variable]
                    && *value < lower.value
                {
                    out = Some((variable, true));
                } else if let Some(upper) = &self.upper[variable]
                    && *value > upper.value
                {
                    out = Some((variable, false));
                }
            }
            let Some((basic, below)) = out else {
                return Checked::Holds;
            };
            if self.operations >= budget {
                return Checked::Stopped;
            }
            let Some(at) = self.row_of[basic] else {
                return Checked::Stopped;
            };
            // The nonbasic variable of least number that can move it.
            let mut entering: Option<(usize, Rational)> = None;
            for (variable, coefficient) in &self.rows[at].terms {
                let up = coefficient.is_negative() != below;
                let room = if up {
                    self.upper[*variable]
                        .as_ref()
                        .is_none_or(|upper| self.values[*variable] < upper.value)
                } else {
                    self.lower[*variable]
                        .as_ref()
                        .is_none_or(|lower| self.values[*variable] > lower.value)
                };
                if room && entering.as_ref().is_none_or(|(least, _)| variable < least) {
                    entering = Some((*variable, coefficient.clone()));
                }
            }
            let Some((entering, coefficient)) = entering else {
                return Checked::Conflict(self.conflict(at, below));
            };
            let target = if below {
                self.lower[basic].as_ref().map(|bound| bound.value.clone())
            } else {
                self.upper[basic].as_ref().map(|bound| bound.value.clone())
            };
            let Some(target) = target else {
                return Checked::Stopped;
            };
            self.pivot_and_update(basic, target, entering, &coefficient);
        }
    }

    /// The facts of the bounds that keep a basic variable out of its own,
    /// each with its multiplier.
    fn conflict(&self, at: usize, below: bool) -> Vec<(Reason, Rational)> {
        let row = &self.rows[at];
        let one = Rational::whole(Integer::ONE);
        let mut parts = Vec::with_capacity(row.terms.len() + 1);
        let own = if below {
            &self.lower[row.basic]
        } else {
            &self.upper[row.basic]
        };
        if let Some(own) = own {
            parts.push((own.reason.clone(), one));
        }
        for (variable, coefficient) in &row.terms {
            // Below: those with a coefficient above zero at their upper
            // bound, the others at their lower one; above, the other way.
            let upper = coefficient.is_negative() != below;
            let bound = if upper {
                &self.upper[*variable]
            } else {
                &self.lower[*variable]
            };
            let multiplier = if coefficient.is_negative() {
                coefficient.negated()
            } else {
                coefficient.clone()
            };
            if let Some(bound) = bound {
                parts.push((bound.reason.clone(), multiplier));
            }
        }
        parts
    }

    fn pivot_and_update(
        &mut self,
        basic: usize,
        value: Delta,
        entering: usize,
        coefficient: &Rational,
    ) {
        self.operations += 1;
        let theta = value.minus(&self.values[basic]).divided(coefficient);
        self.values[basic] = value;
        self.values[entering] = self.values[entering].plus(&theta);
        for row in &self.rows {
            if row.basic == basic {
                continue;
            }
            if let Some((_, of)) = row.terms.iter().find(|(variable, _)| *variable == entering) {
                self.values[row.basic] = self.values[row.basic].plus(&theta.times(of));
            }
        }
        self.pivot(basic, entering, coefficient);
    }

    /// Makes `entering` basic in the row of `basic`.
    fn pivot(&mut self, basic: usize, entering: usize, coefficient: &Rational) {
        let Some(at) = self.row_of[basic] else { return };
        // entering = (basic - Σ others) / coefficient.
        let inverse = Rational::whole(Integer::ONE).divided(coefficient);
        let mut terms: Vec<(usize, Rational)> = vec![(basic, inverse.clone())];
        for (variable, of) in &self.rows[at].terms {
            if *variable != entering {
                terms.push((*variable, of.times(&inverse).negated()));
            }
        }
        self.rows[at] = Row {
            basic: entering,
            terms: terms.clone(),
        };
        self.row_of[basic] = None;
        self.row_of[entering] = Some(at);
        if self.places.len() < self.values.len() {
            self.places.resize(self.values.len(), None);
        }
        for other in 0..self.rows.len() {
            if other == at {
                continue;
            }
            let Some(place) = self.rows[other]
                .terms
                .iter()
                .position(|(variable, _)| *variable == entering)
            else {
                continue;
            };
            let row = &mut self.rows[other].terms;
            let (_, of) = row.swap_remove(place);
            // Each term of the row by its variable, so each term added
            // finds its own in one look.
            self.operations += row.len() as u64;
            for (place, (variable, _)) in row.iter().enumerate() {
                self.places[*variable] = Some(place as u32);
            }
            for (variable, by) in &terms {
                self.operations += (of.words() * by.words()) as u64;
                added(row, &mut self.places, *variable, of.times(by));
            }
            unplaced(row, &mut self.places);
        }
    }
}

/// Adds a coefficient to the term of a variable in a row whose terms
/// `places` holds the place of: the term is found in one look.
fn added(
    row: &mut Vec<(usize, Rational)>,
    places: &mut [Option<u32>],
    variable: usize,
    coefficient: Rational,
) {
    match places[variable] {
        Some(place) => {
            let term = &mut row[place as usize].1;
            *term = term.plus(&coefficient);
        }
        None => {
            places[variable] = Some(row.len() as u32);
            row.push((variable, coefficient));
        }
    }
}

/// Clears `places` of a row's terms and drops those that came to zero.
fn unplaced(row: &mut Vec<(usize, Rational)>, places: &mut [Option<u32>]) {
    row.retain(|(variable, coefficient)| {
        places[*variable] = None;
        !coefficient.is_zero()
    });
}
