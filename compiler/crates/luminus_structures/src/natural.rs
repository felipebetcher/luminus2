//! Arithmetic on natural numbers of any size.
//!
//! A number is a slice of words of 32 bits, the lowest first, with no
//! zero word at its high end: zero is the empty slice, and a number has
//! one spelling. Every function takes numbers so written and gives one
//! so written. This is what the rules trust where they compute a
//! function of the library on closed numbers (`luminus_rules`,
//! `numbers.rs`), so it is written here, with the schoolbook algorithms
//! and nothing faster: the least there is to trust.
//!
//! | Operation | Time, in words | Source |
//! |---|---|---|
//! | `compare`, `sum`, `difference`, the shifts | O(n) | |
//! | `product` | O(n·m) | Knuth, TAOCP 2, 4.3.1, algorithm M |
//! | `quotient_and_remainder` | O((n - m + 1)·m) | Knuth, TAOCP 2, 4.3.1, algorithm D; Warren, Hacker's Delight, `divmnu` |
//! | `from_decimal`, `to_decimal` | O(n²), nine digits a step | |
//! | `from_hex` | O(n), eight digits a word | |
//!
//! Space: the result. A decimal numeral is the one thing that costs more
//! than its bits: reading d digits is d²/81 steps of a word, and a
//! conversion that divides and conquers needs a product faster than the
//! schoolbook one to gain anything.
//!
//! Algorithm D estimates each digit of the quotient from the two high
//! words of what is left and corrects it, and its last correction, the
//! add back, is taken about twice in 2^32 digits. `divide` is therefore
//! written over a base of any number of bits, and tested over words of 8
//! bits, where that step is common.

use std::cmp::Ordering;

/// The number with no zero word at its high end.
fn trimmed(mut words: Vec<u32>) -> Vec<u32> {
    while words.last() == Some(&0) {
        words.pop();
    }
    words
}

/// The number of a machine word.
#[must_use]
pub fn from_word(value: u64) -> Vec<u32> {
    #[allow(clippy::cast_possible_truncation)]
    trimmed(vec![value as u32, (value >> 32) as u32])
}

/// The number as a machine word, where it is below 2^64.
#[must_use]
pub fn to_word(number: &[u32]) -> Option<u64> {
    match *number {
        [] => Some(0),
        [low] => Some(u64::from(low)),
        [low, high] => Some(u64::from(low) | u64::from(high) << 32),
        _ => None,
    }
}

/// How many bits the number has: zero for zero. O(1).
#[must_use]
pub fn bits(number: &[u32]) -> u64 {
    match number.last() {
        None => 0,
        Some(high) => number.len() as u64 * 32 - u64::from(high.leading_zeros()),
    }
}

/// The order of two numbers. O(n).
#[must_use]
pub fn compare(left: &[u32], right: &[u32]) -> Ordering {
    left.len()
        .cmp(&right.len())
        .then_with(|| left.iter().rev().cmp(right.iter().rev()))
}

/// The sum. O(n).
#[must_use]
pub fn sum(left: &[u32], right: &[u32]) -> Vec<u32> {
    let (long, short) = if left.len() >= right.len() {
        (left, right)
    } else {
        (right, left)
    };
    let mut words = Vec::with_capacity(long.len() + 1);
    let mut carry = 0u64;
    for (position, &word) in long.iter().enumerate() {
        let total = u64::from(word) + u64::from(short.get(position).copied().unwrap_or(0)) + carry;
        #[allow(clippy::cast_possible_truncation)]
        words.push(total as u32);
        carry = total >> 32;
    }
    if carry != 0 {
        words.push(1);
    }
    words
}

/// The difference, or none where `right` is above `left`. O(n).
#[must_use]
pub fn difference(left: &[u32], right: &[u32]) -> Option<Vec<u32>> {
    if compare(left, right) == Ordering::Less {
        return None;
    }
    let mut words = Vec::with_capacity(left.len());
    let mut borrow = 0i64;
    for (position, &word) in left.iter().enumerate() {
        let total = i64::from(word) - i64::from(right.get(position).copied().unwrap_or(0)) - borrow;
        #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
        words.push(total as u32);
        borrow = i64::from(total < 0);
    }
    Some(trimmed(words))
}

/// The product. O(n·m).
#[must_use]
pub fn product(left: &[u32], right: &[u32]) -> Vec<u32> {
    if left.is_empty() || right.is_empty() {
        return Vec::new();
    }
    let mut words = vec![0u32; left.len() + right.len()];
    for (low, &factor) in left.iter().enumerate() {
        let mut carry = 0u64;
        for (position, &word) in right.iter().enumerate() {
            let total =
                u64::from(factor) * u64::from(word) + u64::from(words[low + position]) + carry;
            #[allow(clippy::cast_possible_truncation)]
            {
                words[low + position] = total as u32;
            }
            carry = total >> 32;
        }
        #[allow(clippy::cast_possible_truncation)]
        {
            words[low + right.len()] = carry as u32;
        }
    }
    trimmed(words)
}

/// The number times two to the power `count`. O(n + count/32).
#[must_use]
pub fn shifted_left(number: &[u32], count: u64) -> Vec<u32> {
    if number.is_empty() {
        return Vec::new();
    }
    let whole = usize::try_from(count / 32).expect("a shift the memory holds");
    let part = count % 32;
    let mut words = vec![0u32; whole];
    words.reserve(number.len() + 1);
    let mut carry = 0u32;
    for &word in number {
        words.push(word << part | carry);
        carry = if part == 0 { 0 } else { word >> (32 - part) };
    }
    if carry != 0 {
        words.push(carry);
    }
    words
}

/// The number over two to the power `count`, rounded down. O(n).
#[must_use]
pub fn shifted_right(number: &[u32], count: u64) -> Vec<u32> {
    let Ok(whole) = usize::try_from(count / 32) else {
        return Vec::new();
    };
    if whole >= number.len() {
        return Vec::new();
    }
    let part = count % 32;
    let kept = &number[whole..];
    let mut words = Vec::with_capacity(kept.len());
    for (position, &word) in kept.iter().enumerate() {
        let above = kept.get(position + 1).copied().unwrap_or(0);
        words.push(if part == 0 {
            word
        } else {
            word >> part | above << (32 - part)
        });
    }
    trimmed(words)
}

/// The quotient rounded down and the remainder, by a divisor that is not
/// zero. O((n - m + 1)·m).
///
/// # Panics
///
/// Where the divisor is zero.
#[must_use]
pub fn quotient_and_remainder(dividend: &[u32], divisor: &[u32]) -> (Vec<u32>, Vec<u32>) {
    divide::<32>(dividend, divisor)
}

/// Algorithm D over digits of `BITS` bits, each held in a word: the
/// quotient and the remainder of two numbers written in that base.
///
/// # Panics
///
/// Where the divisor is zero.
#[must_use]
pub fn divide<const BITS: u32>(dividend: &[u32], divisor: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let base = 1u64 << BITS;
    let mask = base - 1;
    let low = |value: u64| -> u32 {
        #[allow(clippy::cast_possible_truncation)]
        {
            (value & mask) as u32
        }
    };
    assert!(!divisor.is_empty(), "a division by zero");
    if compare(dividend, divisor) == Ordering::Less {
        return (Vec::new(), dividend.to_vec());
    }
    if let [digit] = *divisor {
        // A divisor of one digit: the short division.
        let mut quotient = vec![0u32; dividend.len()];
        let mut left = 0u64;
        for position in (0..dividend.len()).rev() {
            let part = left << BITS | u64::from(dividend[position]);
            quotient[position] = low(part / u64::from(digit));
            left = part % u64::from(digit);
        }
        return (trimmed(quotient), trimmed(vec![low(left)]));
    }
    // D1: both are shifted so that the high digit of the divisor has
    // its high bit set, which keeps each estimate within two of the
    // digit.
    let length = divisor.len();
    let shift = divisor[length - 1].leading_zeros() - (32 - BITS);
    let mut scaled = vec![0u32; length];
    for position in (0..length).rev() {
        let below = if position == 0 || shift == 0 {
            0
        } else {
            u64::from(divisor[position - 1]) >> (BITS - shift)
        };
        scaled[position] = low(u64::from(divisor[position]) << shift | below);
    }
    let mut left = vec![0u32; dividend.len() + 1];
    for position in (0..=dividend.len()).rev() {
        let here = dividend.get(position).copied().unwrap_or(0);
        let below = if position == 0 || shift == 0 {
            0
        } else {
            u64::from(dividend[position - 1]) >> (BITS - shift)
        };
        left[position] = low(u64::from(here) << shift | below);
    }
    let digits = dividend.len() - length;
    let mut quotient = vec![0u32; digits + 1];
    let high = u64::from(scaled[length - 1]);
    let next = u64::from(scaled[length - 2]);
    for digit in (0..=digits).rev() {
        // D3: the estimate from the two high digits, corrected by the
        // third.
        let top = u64::from(left[digit + length]) << BITS | u64::from(left[digit + length - 1]);
        let mut estimate = top / high;
        let mut rest = top % high;
        while estimate >= base
            || estimate * next > (rest << BITS | u64::from(left[digit + length - 2]))
        {
            estimate -= 1;
            rest += high;
            if rest >= base {
                break;
            }
        }
        // D4: the estimate times the divisor leaves what is left.
        let mut borrow = 0i64;
        let mut carry = 0u64;
        for position in 0..length {
            let times = estimate * u64::from(scaled[position]) + carry;
            carry = times >> BITS;
            #[allow(clippy::cast_possible_wrap)]
            let total = i64::from(left[digit + position]) - borrow - (times & mask) as i64;
            #[allow(clippy::cast_sign_loss)]
            {
                left[digit + position] = low(total as u64);
            }
            borrow = i64::from(total < 0);
        }
        #[allow(clippy::cast_possible_wrap)]
        let total = i64::from(left[digit + length]) - borrow - carry as i64;
        #[allow(clippy::cast_sign_loss)]
        {
            left[digit + length] = low(total as u64);
        }
        // D6: the estimate was one too large; the divisor is added
        // back.
        if total < 0 {
            estimate -= 1;
            let mut carry = 0u64;
            for position in 0..length {
                let sum = u64::from(left[digit + position]) + u64::from(scaled[position]) + carry;
                left[digit + position] = low(sum);
                carry = sum >> BITS;
            }
            left[digit + length] = low(u64::from(left[digit + length]) + carry);
        }
        quotient[digit] = low(estimate);
    }
    // D8: what is left, shifted back, is the remainder.
    let mut remainder = vec![0u32; length];
    for (position, word) in remainder.iter_mut().enumerate() {
        let above = if shift == 0 {
            0
        } else {
            u64::from(left[position + 1]) << (BITS - shift)
        };
        *word = low(u64::from(left[position]) >> shift | above);
    }
    (trimmed(quotient), trimmed(remainder))
}

/// The greatest power of ten in a word, and its digits.
// tidy(constant): the base of a numeral written in decimal, nine digits at a time
const CHUNK: u32 = 1_000_000_000;
const CHUNK_DIGITS: usize = 9;

/// The number a run of decimal digits writes. O(d²/81) for d digits.
///
/// # Panics
///
/// Where a byte is no decimal digit.
#[must_use]
pub fn from_decimal(digits: &[u8]) -> Vec<u32> {
    let mut words: Vec<u32> = Vec::with_capacity(digits.len() / CHUNK_DIGITS + 1);
    let first = digits.len() % CHUNK_DIGITS;
    let (head, rest) = digits.split_at(first);
    let chunks = std::iter::once(head)
        .filter(|head| !head.is_empty())
        .chain(rest.chunks(CHUNK_DIGITS));
    for chunk in chunks {
        let mut value = 0u32;
        let mut scale = 1u32;
        for &byte in chunk {
            assert!(byte.is_ascii_digit(), "a decimal digit");
            value = value * 10 + u32::from(byte - b'0');
            scale *= 10;
        }
        // The number so far times the scale of the chunk, plus the
        // chunk.
        let mut carry = u64::from(value);
        for word in &mut words {
            let total = u64::from(*word) * u64::from(scale) + carry;
            #[allow(clippy::cast_possible_truncation)]
            {
                *word = total as u32;
            }
            carry = total >> 32;
        }
        if carry != 0 {
            #[allow(clippy::cast_possible_truncation)]
            words.push(carry as u32);
        }
    }
    words
}

/// The number of hexadecimal digits, the most significant first. O(n).
///
/// # Panics
///
/// Where a byte is no hexadecimal digit.
#[must_use]
pub fn from_hex(digits: &[u8]) -> Vec<u32> {
    let mut words: Vec<u32> = digits
        .rchunks(8)
        .map(|chunk| {
            chunk.iter().fold(0u32, |word, &byte| {
                let digit = char::from(byte).to_digit(16).expect("a hexadecimal digit");
                (word << 4) | digit
            })
        })
        .collect();
    while words.last() == Some(&0) {
        words.pop();
    }
    words
}

/// The number in decimal digits. O(n²).
#[must_use]
pub fn to_decimal(number: &[u32]) -> String {
    if number.is_empty() {
        return "0".to_owned();
    }
    let mut left = number.to_vec();
    let mut chunks = Vec::new();
    while !left.is_empty() {
        let mut rest = 0u64;
        for word in left.iter_mut().rev() {
            let part = rest << 32 | u64::from(*word);
            #[allow(clippy::cast_possible_truncation)]
            {
                *word = (part / u64::from(CHUNK)) as u32;
            }
            rest = part % u64::from(CHUNK);
        }
        left = trimmed(left);
        chunks.push(rest);
    }
    let mut text = String::with_capacity(chunks.len() * CHUNK_DIGITS);
    for (position, chunk) in chunks.iter().rev().enumerate() {
        if position == 0 {
            text.push_str(&chunk.to_string());
        } else {
            text.push_str(&format!("{chunk:09}"));
        }
    }
    text
}
