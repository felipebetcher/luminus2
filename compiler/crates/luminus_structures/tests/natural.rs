//! The arithmetic on natural numbers through its public interface: each
//! operation against the machine's on numbers a word holds, the
//! identities that fix a quotient and a remainder on numbers of many
//! words, algorithm D over digits of 8 bits, where its add back is
//! common, the inputs of Hacker's Delight that reach it at 32 bits, and
//! decimal numerals both ways.

use std::cmp::Ordering;

use luminus_structures::natural::{
    bits, compare, difference, divide, from_decimal, from_word, product, quotient_and_remainder,
    shifted_left, shifted_right, sum, to_decimal, to_word,
};

/// A sequence of words that repeats for a seed (xorshift).
struct Words(u64);

impl Words {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    /// A number of up to `most` words, with runs of zeros and of ones,
    /// which is where a carry and an estimate go wrong.
    fn number(&mut self, most: u64) -> Vec<u32> {
        let length = self.next() % (most + 1);
        let mut words: Vec<u32> = (0..length)
            .map(|_| match self.next() % 4 {
                0 => 0,
                1 => u32::MAX,
                2 => 0x8000_0000,
                _ => (self.next() >> 16) as u32,
            })
            .collect();
        while words.last() == Some(&0) {
            words.pop();
        }
        words
    }
}

fn wide(number: &[u32]) -> u128 {
    number
        .iter()
        .rev()
        .fold(0, |value, &word| value << 32 | u128::from(word))
}

fn of_wide(mut value: u128) -> Vec<u32> {
    let mut words = Vec::new();
    while value != 0 {
        words.push(value as u32);
        value >>= 32;
    }
    words
}

/// The quotient and the remainder are the only two numbers with
/// `q·d + r = n` and `r < d`.
fn divides(dividend: &[u32], divisor: &[u32]) {
    let (quotient, remainder) = quotient_and_remainder(dividend, divisor);
    assert_eq!(compare(&remainder, divisor), Ordering::Less);
    assert_eq!(sum(&product(&quotient, divisor), &remainder), dividend);
    assert_ne!(quotient.last(), Some(&0));
    assert_ne!(remainder.last(), Some(&0));
}

#[test]
fn agrees_with_the_machine_on_two_words() {
    let mut words = Words(0x9e37_79b9_7f4a_7c15);
    for _ in 0..20_000 {
        let (a, b) = (words.number(2), words.number(2));
        let (x, y) = (wide(&a), wide(&b));
        assert_eq!(wide(&sum(&a, &b)), x + y);
        assert_eq!(wide(&product(&a, &b)), x * y);
        assert_eq!(compare(&a, &b), x.cmp(&y));
        assert_eq!(difference(&a, &b).map(|d| wide(&d)), x.checked_sub(y));
        if let (Some(q), Some(r)) = (x.checked_div(y), x.checked_rem(y)) {
            let (quotient, remainder) = quotient_and_remainder(&a, &b);
            assert_eq!((wide(&quotient), wide(&remainder)), (q, r));
        }
        let count = words.next() % 60;
        assert_eq!(wide(&shifted_left(&a, count)), x << count);
        assert_eq!(wide(&shifted_right(&a, count)), x >> count);
        assert_eq!(u128::from(bits(&a)), 128 - u128::from(x.leading_zeros()));
        assert_eq!(to_word(&a).map(u128::from), Some(x));
        assert_eq!(from_word(x as u64), a);
    }
}

#[test]
fn identities_hold_on_many_words() {
    let mut words = Words(0x2545_f491_4f6c_dd1d);
    for _ in 0..3_000 {
        let (a, b, c) = (words.number(12), words.number(7), words.number(5));
        // The sum and the difference undo each other, and the product
        // distributes.
        assert_eq!(difference(&sum(&a, &b), &b).as_deref(), Some(&a[..]));
        assert_eq!(
            product(&sum(&a, &b), &c),
            sum(&product(&a, &c), &product(&b, &c))
        );
        assert_eq!(product(&a, &b), product(&b, &a));
        if !b.is_empty() {
            divides(&a, &b);
            divides(&product(&a, &b), &b);
            divides(&sum(&product(&a, &b), &c), &b);
        }
        let count = words.next() % 200;
        assert_eq!(shifted_right(&shifted_left(&a, count), count), a);
        assert_eq!(
            shifted_left(&a, count),
            product(&a, &shifted_left(&[1], count))
        );
    }
}

/// Over digits of 8 bits the estimate is one too large, and the divisor
/// added back, once in a few hundred digits: every number of this test
/// is one the machine divides.
#[test]
fn division_over_small_digits_agrees_with_the_machine() {
    let digits = |mut value: u64| {
        let mut digits = Vec::new();
        while value != 0 {
            digits.push((value & 0xff) as u32);
            value >>= 8;
        }
        digits
    };
    let value = |digits: &[u32]| {
        digits
            .iter()
            .rev()
            .fold(0u64, |value, &digit| value << 8 | u64::from(digit))
    };
    let mut words = Words(0xdead_beef_cafe_f00d);
    for _ in 0..400_000 {
        let shape = words.next();
        let n = words.next() >> (shape % 56);
        let mut d = words.next() >> (16 + (shape >> 8) % 48);
        // Divisors whose second digit is high and dividends close above
        // a multiple are where the estimate overshoots.
        if shape >> 20 & 1 == 1 {
            d |= 0xff << (8 * ((shape >> 24) % 4));
        }
        if d == 0 {
            continue;
        }
        let (q, r) = divide::<8>(&digits(n), &digits(d));
        assert_eq!((value(&q), value(&r)), (n / d, n % d), "{n} by {d}");
    }
    // Every dividend of three digits by every divisor of two.
    for n in (0..1u64 << 24).step_by(7) {
        for d in [
            0x0100, 0x01ff, 0x7fff, 0x8000, 0x80ff, 0xff00, 0xffff, 0x8001,
        ] {
            let (q, r) = divide::<8>(&digits(n), &digits(d));
            assert_eq!((value(&q), value(&r)), (n / d, n % d));
        }
    }
}

/// The inputs of `divmnu` in Hacker's Delight, among them those that
/// reach the add back at 32 bits.
#[test]
fn hackers_delight_inputs_divide() {
    let cases: [(&[u32], &[u32]); 12] = [
        (&[3], &[2]),
        (&[0xffff_ffff], &[1]),
        (&[0xffff_ffff, 0xffff_ffff], &[0xffff_ffff]),
        (&[0x89ab, 0x4567, 0x0123], &[0, 1]),
        (&[0, 0xffff_fffe, 0x8000_0000], &[0xffff_ffff, 0x8000_0000]),
        (&[3, 0, 0x8000_0000], &[1, 0, 0x2000_0000]),
        (&[0, 0, 0x8000_0000, 0x7fff_ffff], &[1, 0, 0x8000_0000]),
        (&[0, 0xfffe_0000, 0x8000_0000], &[0xffff_ffff, 0x8000_0000]),
        (&[0x0000_0003, 0, 0, 0x8000_0000], &[1, 0, 0x8000_0000]),
        (&[0, 0, 0, 1], &[0xffff_ffff, 0xffff_ffff]),
        (
            &[0xffff_ffff, 0xffff_ffff, 0xffff_ffff, 0x7fff_ffff],
            &[0xffff_ffff, 0xffff_ffff, 0x8000_0000],
        ),
        (&[0, 0x8000_0000, 0x7fff_ffff], &[1, 0x8000_0000]),
    ];
    for (dividend, divisor) in cases {
        divides(dividend, divisor);
    }
}

#[test]
#[should_panic(expected = "a division by zero")]
fn zero_divides_nothing() {
    let _ = quotient_and_remainder(&[1], &[]);
}

#[test]
fn decimal_numerals_are_read_and_written() {
    assert_eq!(from_decimal(b"0"), Vec::<u32>::new());
    assert_eq!(from_decimal(b"000"), Vec::<u32>::new());
    assert_eq!(to_decimal(&[]), "0");
    assert_eq!(
        from_decimal(b"18446744073709551616"),
        shifted_left(&[1], 64)
    );
    assert_eq!(
        to_decimal(&shifted_left(&[1], 128)),
        "340282366920938463463374607431768211456"
    );
    let mut words = Words(0x1234_5678_9abc_def1);
    for _ in 0..500 {
        let number = words.number(40);
        let text = to_decimal(&number);
        assert_eq!(from_decimal(text.as_bytes()), number);
        if let Some(word) = to_word(&number) {
            assert_eq!(text, word.to_string());
        }
        let value = words.next() as u128 * words.next() as u128;
        assert_eq!(to_decimal(&of_wide(value)), value.to_string());
        assert_eq!(wide(&from_decimal(value.to_string().as_bytes())), value);
    }
}

/// A sum, a comparison and a shift cost the words read: a count of the
/// words written at a size and at twice it.
#[test]
fn a_sum_costs_its_words() {
    let at = |words: usize| {
        let a = vec![u32::MAX; words];
        (sum(&a, &a).len(), shifted_left(&a, 31).len())
    };
    assert_eq!(at(1000), (1001, 1001));
    assert_eq!(at(2000), (2001, 2001));
}
