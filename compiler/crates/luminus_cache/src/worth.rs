//! What a value is worth: which goes first when the store is full.
//!
//! Greedy-Dual-Size-Frequency (Cherkasova, "Improving WWW proxy
//! performance with Greedy-Dual-Size-Frequency caching policy", HP Labs
//! HPL-98-69, 1998), the frequency added to the Greedy-Dual-Size of Cao
//! and Irani ("Cost-aware WWW proxy caching algorithms", USITS 1997), as
//! Squid offers it (`cache_replacement_policy heap GDSF`). A value is worth
//!
//! ```text
//! clock + hits * cost / bytes
//! ```
//!
//! where `cost` is the steps it took to make, `hits` the times it was
//! taken (one when written), `bytes` what it holds, and `clock` the worth
//! of the last value the store let go. The value of least worth goes
//! first. So a value is kept for what it saved over what it holds, and
//! the clock ages every value against those written or taken after it:
//! one that saved much once and is never taken again falls below the
//! newer ones as the clock rises past it, with no timestamp, the same on
//! every machine.
//!
//! The worth is an integer, the ratio in fixed point, and it saturates at
//! the largest the store can hold. Neither changes an answer: worth only
//! orders what goes first.
//!
//! Time: O(1) operations on words.

use crate::key::Steps;

/// The bits of fixed point of the ratio of steps to bytes, so that values
/// cheaper than a step a byte are still ordered by what they saved.
// tidy(constant): tuning: the fixed point of the worth of a value, which orders only what the store
// lets go first
const FRACTION: u32 = 16;

/// The worth of a value of `bytes` taken `hits` times, at `clock`.
pub(crate) fn worth(clock: i64, hits: u64, cost: Steps, bytes: usize) -> i64 {
    let saved = u128::from(hits) * u128::from(cost.count());
    let ratio = saved.saturating_mul(1 << FRACTION) / (bytes.max(1) as u128);
    let worth = u128::from(clock.max(0).unsigned_abs()).saturating_add(ratio);
    i64::try_from(worth).unwrap_or(i64::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_value_is_worth_what_it_saved_over_what_it_holds() {
        let cheap = worth(0, 1, Steps::new(100), 1000);
        let dear = worth(0, 1, Steps::new(1000), 1000);
        let large = worth(0, 1, Steps::new(1000), 10_000);
        let taken = worth(0, 3, Steps::new(100), 1000);
        assert!(cheap < dear && large < dear && cheap < taken);
        assert_eq!(worth(7, 0, Steps::new(100), 1000), 7);
    }

    #[test]
    fn worth_saturates_and_never_wraps() {
        let most = worth(i64::MAX, u64::MAX, Steps::new(u64::MAX), 0);
        assert_eq!(most, i64::MAX);
        assert_eq!(worth(-5, 0, Steps::new(0), 0), 0);
    }
}
