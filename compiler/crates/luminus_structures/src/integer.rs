//! Integers and rational numbers of any size, over `natural`.
//!
//! An `Integer` is a machine word while its value fits one, and a sign
//! with a magnitude of words past that: the numbers of a decided hole are
//! small almost always, and a word costs no allocation. Each value has
//! one spelling (`Integer::Large` only past the range of `i64`), so two
//! are equal where their fields are. A `Rational` is a numerator and a
//! denominator above zero with no common factor, so it too has one
//! spelling.
//!
//! The rules check a certificate with these, so they are what is
//! trusted there beside `natural`: each operation on two words is the
//! checked operation of the machine, and goes to the words of `natural`
//! where that overflows.
//!
//! | Operation | Time, in words |
//! |---|---|
//! | sum, difference, order, negation | O(n) |
//! | product | O(n·m) |
//! | quotient rounded down, `gcd` | as `natural::quotient_and_remainder`; `gcd` by Euclid, O(n) divisions |
//!
//! Space: the result.

use std::cmp::Ordering;
use std::fmt;

use crate::natural;

/// An integer of any size.
#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Integer {
    /// A value in the range of `i64`.
    Small(i64),
    /// A value past it: whether it is below zero, and its magnitude.
    Large { negative: bool, magnitude: Vec<u32> },
}

impl Integer {
    pub const ZERO: Self = Self::Small(0);
    pub const ONE: Self = Self::Small(1);

    /// The integer of a sign and a magnitude.
    #[must_use]
    pub fn from_parts(negative: bool, magnitude: Vec<u32>) -> Self {
        if let Some(word) = natural::to_word(&magnitude) {
            if !negative && let Ok(small) = i64::try_from(word) {
                return Self::Small(small);
            }
            if negative && word <= 1 << 63 {
                #[allow(clippy::cast_possible_wrap)]
                return Self::Small((word as i64).wrapping_neg());
            }
        }
        Self::Large {
            negative: negative && !magnitude.is_empty(),
            magnitude,
        }
    }

    /// The integer of a natural number written in words.
    #[must_use]
    pub fn from_natural(magnitude: &[u32]) -> Self {
        Self::from_parts(false, magnitude.to_vec())
    }

    /// Whether it is below zero, and its magnitude.
    #[must_use]
    pub fn parts(&self) -> (bool, Vec<u32>) {
        match self {
            Self::Small(value) => (*value < 0, natural::from_word(value.unsigned_abs())),
            Self::Large {
                negative,
                magnitude,
            } => (*negative, magnitude.clone()),
        }
    }

    /// The magnitude, as words.
    #[must_use]
    pub fn magnitude(&self) -> Vec<u32> {
        self.parts().1
    }

    /// How many words it is written in: one while it fits a word.
    #[must_use]
    pub fn words(&self) -> usize {
        match self {
            Self::Small(_) => 1,
            Self::Large { magnitude, .. } => magnitude.len(),
        }
    }

    #[must_use]
    pub fn is_zero(&self) -> bool {
        matches!(self, Self::Small(0))
    }

    #[must_use]
    pub fn is_negative(&self) -> bool {
        match self {
            Self::Small(value) => *value < 0,
            Self::Large { negative, .. } => *negative,
        }
    }

    #[must_use]
    pub fn is_positive(&self) -> bool {
        !self.is_zero() && !self.is_negative()
    }

    /// The value, where it fits a word.
    #[must_use]
    pub fn small(&self) -> Option<i64> {
        match self {
            Self::Small(value) => Some(*value),
            Self::Large { .. } => None,
        }
    }

    #[must_use]
    pub fn negated(&self) -> Self {
        match self {
            Self::Small(value) => match value.checked_neg() {
                Some(negated) => Self::Small(negated),
                None => Self::from_parts(false, natural::from_word(value.unsigned_abs())),
            },
            Self::Large {
                negative,
                magnitude,
            } => Self::from_parts(!negative, magnitude.clone()),
        }
    }

    #[must_use]
    pub fn absolute(&self) -> Self {
        if self.is_negative() {
            self.negated()
        } else {
            self.clone()
        }
    }

    #[must_use]
    pub fn plus(&self, other: &Self) -> Self {
        if let (Self::Small(left), Self::Small(right)) = (self, other)
            && let Some(sum) = left.checked_add(*right)
        {
            return Self::Small(sum);
        }
        let ((left_negative, left), (right_negative, right)) = (self.parts(), other.parts());
        if left_negative == right_negative {
            return Self::from_parts(left_negative, natural::sum(&left, &right));
        }
        match natural::compare(&left, &right) {
            Ordering::Less => Self::from_parts(
                right_negative,
                natural::difference(&right, &left).unwrap_or_default(),
            ),
            Ordering::Equal | Ordering::Greater => Self::from_parts(
                left_negative,
                natural::difference(&left, &right).unwrap_or_default(),
            ),
        }
    }

    #[must_use]
    pub fn minus(&self, other: &Self) -> Self {
        self.plus(&other.negated())
    }

    #[must_use]
    pub fn times(&self, other: &Self) -> Self {
        if let (Self::Small(left), Self::Small(right)) = (self, other)
            && let Some(product) = left.checked_mul(*right)
        {
            return Self::Small(product);
        }
        let ((left_negative, left), (right_negative, right)) = (self.parts(), other.parts());
        Self::from_parts(
            left_negative != right_negative,
            natural::product(&left, &right),
        )
    }

    /// The quotient rounded down and the remainder, which is at least
    /// zero, by a divisor above zero.
    ///
    /// # Panics
    ///
    /// Where the divisor is not above zero.
    #[must_use]
    pub fn floor_divided(&self, divisor: &Self) -> (Self, Self) {
        assert!(
            divisor.is_positive(),
            "a division by a number not above zero"
        );
        if let (Self::Small(dividend), Self::Small(by)) = (self, divisor) {
            return (
                Self::Small(dividend.div_euclid(*by)),
                Self::Small(dividend.rem_euclid(*by)),
            );
        }
        let ((negative, magnitude), divisor_words) = (self.parts(), divisor.magnitude());
        let (quotient, remainder) = natural::quotient_and_remainder(&magnitude, &divisor_words);
        if !negative {
            return (
                Self::from_natural(&quotient),
                Self::from_natural(&remainder),
            );
        }
        if remainder.is_empty() {
            return (Self::from_parts(true, quotient), Self::ZERO);
        }
        // -m = -(q·d + r) = -(q + 1)·d + (d - r).
        (
            Self::from_parts(true, natural::sum(&quotient, &[1])),
            Self::from_natural(
                &natural::difference(&divisor_words, &remainder).unwrap_or_default(),
            ),
        )
    }

    /// The quotient rounded up, by a divisor above zero.
    #[must_use]
    pub fn ceiling_divided(&self, divisor: &Self) -> Self {
        self.negated().floor_divided(divisor).0.negated()
    }

    /// The greatest common divisor of two magnitudes; zero of two zeros.
    #[must_use]
    pub fn gcd(&self, other: &Self) -> Self {
        if let (Self::Small(left), Self::Small(right)) = (self, other) {
            let (mut a, mut b) = (left.unsigned_abs(), right.unsigned_abs());
            while b != 0 {
                (a, b) = (b, a % b);
            }
            return Self::from_parts(false, natural::from_word(a));
        }
        let (mut a, mut b) = (self.magnitude(), other.magnitude());
        while !b.is_empty() {
            let remainder = natural::quotient_and_remainder(&a, &b).1;
            a = b;
            b = remainder;
        }
        Self::from_natural(&a)
    }
}

impl Default for Integer {
    fn default() -> Self {
        Self::ZERO
    }
}

impl From<i64> for Integer {
    fn from(value: i64) -> Self {
        Self::Small(value)
    }
}

impl Ord for Integer {
    fn cmp(&self, other: &Self) -> Ordering {
        if let (Self::Small(left), Self::Small(right)) = (self, other) {
            return left.cmp(right);
        }
        let ((left_negative, left), (right_negative, right)) = (self.parts(), other.parts());
        match (left_negative, right_negative) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => natural::compare(&left, &right),
            (true, true) => natural::compare(&right, &left),
        }
    }
}

impl PartialOrd for Integer {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Integer {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Small(value) => write!(formatter, "{value}"),
            Self::Large {
                negative,
                magnitude,
            } => {
                if *negative {
                    write!(formatter, "-")?;
                }
                write!(formatter, "{}", natural::to_decimal(magnitude))
            }
        }
    }
}

impl fmt::Debug for Integer {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, formatter)
    }
}

/// A rational number: a numerator and a denominator above zero, with no
/// common factor.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Rational {
    numerator: Integer,
    denominator: Integer,
}

impl Rational {
    pub const ZERO: Self = Self {
        numerator: Integer::ZERO,
        denominator: Integer::ONE,
    };

    /// The fraction of two integers, the second not zero.
    ///
    /// # Panics
    ///
    /// Where the denominator is zero.
    #[must_use]
    pub fn new(numerator: Integer, denominator: Integer) -> Self {
        assert!(!denominator.is_zero(), "a fraction over zero");
        let (numerator, denominator) = if denominator.is_negative() {
            (numerator.negated(), denominator.negated())
        } else {
            (numerator, denominator)
        };
        let common = numerator.gcd(&denominator);
        if common == Integer::ONE {
            return Self {
                numerator,
                denominator,
            };
        }
        Self {
            numerator: numerator.floor_divided(&common).0,
            denominator: denominator.floor_divided(&common).0,
        }
    }

    #[must_use]
    pub fn whole(value: Integer) -> Self {
        Self {
            numerator: value,
            denominator: Integer::ONE,
        }
    }

    /// How many words its numerator and denominator are written in.
    #[must_use]
    pub fn words(&self) -> usize {
        self.numerator.words() + self.denominator.words()
    }

    #[must_use]
    pub fn numerator(&self) -> &Integer {
        &self.numerator
    }

    #[must_use]
    pub fn denominator(&self) -> &Integer {
        &self.denominator
    }

    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.numerator.is_zero()
    }

    #[must_use]
    pub fn is_negative(&self) -> bool {
        self.numerator.is_negative()
    }

    #[must_use]
    pub fn is_whole(&self) -> bool {
        self.denominator == Integer::ONE
    }

    #[must_use]
    pub fn negated(&self) -> Self {
        Self {
            numerator: self.numerator.negated(),
            denominator: self.denominator.clone(),
        }
    }

    #[must_use]
    pub fn plus(&self, other: &Self) -> Self {
        if self.denominator == other.denominator {
            return Self::new(
                self.numerator.plus(&other.numerator),
                self.denominator.clone(),
            );
        }
        Self::new(
            self.numerator
                .times(&other.denominator)
                .plus(&other.numerator.times(&self.denominator)),
            self.denominator.times(&other.denominator),
        )
    }

    #[must_use]
    pub fn minus(&self, other: &Self) -> Self {
        self.plus(&other.negated())
    }

    #[must_use]
    pub fn times(&self, other: &Self) -> Self {
        Self::new(
            self.numerator.times(&other.numerator),
            self.denominator.times(&other.denominator),
        )
    }

    /// The quotient by a number that is not zero.
    #[must_use]
    pub fn divided(&self, other: &Self) -> Self {
        Self::new(
            self.numerator.times(&other.denominator),
            self.denominator.times(&other.numerator),
        )
    }

    /// The greatest integer at most this.
    #[must_use]
    pub fn floor(&self) -> Integer {
        self.numerator.floor_divided(&self.denominator).0
    }

    /// The least integer at least this.
    #[must_use]
    pub fn ceiling(&self) -> Integer {
        self.numerator.ceiling_divided(&self.denominator)
    }
}

impl Ord for Rational {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.denominator == other.denominator {
            return self.numerator.cmp(&other.numerator);
        }
        self.numerator
            .times(&other.denominator)
            .cmp(&other.numerator.times(&self.denominator))
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Rational {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_whole() {
            write!(formatter, "{}", self.numerator)
        } else {
            write!(formatter, "{}/{}", self.numerator, self.denominator)
        }
    }
}

impl fmt::Debug for Rational {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, formatter)
    }
}

#[cfg(test)]
mod tests {
    use super::{Integer, Rational};

    fn large(text: &str) -> Integer {
        let negative = text.starts_with('-');
        let digits = text.trim_start_matches('-').as_bytes();
        Integer::from_parts(negative, crate::natural::from_decimal(digits))
    }

    #[test]
    fn a_word_that_overflows_goes_to_words_and_comes_back() {
        let top = Integer::from(i64::MAX);
        let past = top.plus(&Integer::ONE);
        assert!(matches!(past, Integer::Large { .. }));
        assert_eq!(past.minus(&Integer::ONE), top);
        assert_eq!(
            Integer::from(i64::MIN).negated().negated(),
            Integer::from(i64::MIN)
        );
        let square = past.times(&past);
        assert_eq!(square, large("85070591730234615865843651857942052864"));
        assert_eq!(square.floor_divided(&past).0, past);
    }

    #[test]
    fn a_division_rounds_down_whatever_the_size() {
        for (dividend, divisor) in [(-7, 2), (7, 2), (-8, 2), (0, 3)] {
            let (quotient, remainder) =
                Integer::from(dividend).floor_divided(&Integer::from(divisor));
            assert_eq!(quotient, Integer::from(dividend.div_euclid(divisor)));
            assert_eq!(remainder, Integer::from(dividend.rem_euclid(divisor)));
        }
        let big = large("-100000000000000000000001");
        let (quotient, remainder) = big.floor_divided(&Integer::from(10));
        assert_eq!(quotient, large("-10000000000000000000001"));
        assert_eq!(remainder, Integer::from(9));
        assert_eq!(
            large("-21").ceiling_divided(&Integer::from(4)),
            Integer::from(-5)
        );
    }

    #[test]
    fn a_fraction_has_one_spelling() {
        let half = Rational::new(Integer::from(-2), Integer::from(-4));
        assert_eq!(half, Rational::new(Integer::ONE, Integer::from(2)));
        let sum = half.plus(&Rational::new(Integer::ONE, Integer::from(3)));
        assert_eq!(sum, Rational::new(Integer::from(5), Integer::from(6)));
        assert_eq!(sum.floor(), Integer::ZERO);
        assert_eq!(sum.ceiling(), Integer::ONE);
        assert_eq!(sum.negated().floor(), Integer::from(-1));
        assert!(half < sum);
    }
}
