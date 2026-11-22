//! How a store numbers what it pushes: an `Arena` its handles
//! (`shareable.rs`), the machine its cells. A rule compares two numbers
//! for equality only, so the numbers may be any that tell the values
//! apart.
//!
//! Where debug assertions are on, the profile the tests build, the
//! number of the value pushed at `index` is drawn per run: a cipher of
//! the numbers below 2^31, the index plus an offset, then twice a
//! multiplication by an odd key and an exclusive or with itself shifted
//! 16 bits down, which on 31 bits is its own inverse. A hash, a sort or a
//! sum that reads a number then gives another result under another draw,
//! and a test that compares two draws finds it (`luminus_cli/tests/oracle`).
//! Where they are off, the number is the index, and nothing is drawn or
//! held: it costs nothing.
//!
//! The draw of a run is `LUMINUS_NUMBERING`, a number, and 1 where it is
//! not set; `numbered` gives another to what one thread runs inside it,
//! and to what a stack it grows runs for it (`stack.rs`).
//! Draw 0 numbers by the index.
//!
//! Time: O(1) to number and to read back, five operations on a word.
//! Space: six words of 32 bits in each store, where debug assertions are
//! on.

/// The numbers below this are those a store gives.
#[cfg(debug_assertions)]
const NUMBERS: u32 = 1 << 31;

/// How a store numbers its values: drawn as it is made.
#[derive(Clone, Copy, Debug)]
pub struct Numbering {
    #[cfg(debug_assertions)]
    offset: u32,
    /// The two keys, odd, and their inverses modulo 2^31.
    #[cfg(debug_assertions)]
    keys: [u32; 2],
    #[cfg(debug_assertions)]
    inverses: [u32; 2],
    /// How far the exclusive or shifts: 16, or 31, which changes nothing.
    #[cfg(debug_assertions)]
    shift: u32,
}

#[cfg(debug_assertions)]
std::thread_local! {
    /// The draw `numbered` gives what runs inside it on this thread.
    static DRAW: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
}

/// The finalizer of SplitMix64 (Steele, Lea and Flood, "Fast splittable
/// pseudorandom number generators", OOPSLA 2014): a word whose every bit
/// follows every bit of `word`.
#[cfg(debug_assertions)]
fn mix(word: u64) -> u64 {
    let mut mixed = word.wrapping_add(0x9e37_79b9_7f4a_7c15);
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    mixed ^ (mixed >> 31)
}

/// The inverse of an odd `key` modulo 2^31. Newton's iteration doubles
/// the bits that are right each time: an odd number is its own inverse
/// modulo 8, and four steps reach 2^48.
#[cfg(debug_assertions)]
fn inverse(key: u32) -> u32 {
    let mut inverse = key;
    for _ in 0..4 {
        inverse = inverse.wrapping_mul(2u32.wrapping_sub(key.wrapping_mul(inverse)));
    }
    inverse & (NUMBERS - 1)
}

impl Numbering {
    /// The numbering of the draw in force: `numbered`'s, or the run's.
    #[must_use]
    pub fn drawn() -> Numbering {
        #[cfg(debug_assertions)]
        {
            Numbering::of_draw(DRAW.get().unwrap_or_else(Numbering::draw_of_run))
        }
        #[cfg(not(debug_assertions))]
        Numbering {}
    }

    /// The numbering by place: the value pushed at `index` is numbered
    /// `index`, whatever the draw. For a store that names its values by
    /// numbers as narrow as their count.
    #[must_use]
    pub fn by_place() -> Numbering {
        #[cfg(debug_assertions)]
        {
            Numbering::of_draw(0)
        }
        #[cfg(not(debug_assertions))]
        Numbering {}
    }

    /// The run's draw: `LUMINUS_NUMBERING`, and 1 where it is not set; 0
    /// where debug assertions are off.
    #[must_use]
    pub fn draw_of_run() -> u64 {
        #[cfg(debug_assertions)]
        {
            static RUN: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
            *RUN.get_or_init(|| {
                std::env::var("LUMINUS_NUMBERING").map_or(1, |draw| {
                    draw.parse().expect("LUMINUS_NUMBERING is a number")
                })
            })
        }
        #[cfg(not(debug_assertions))]
        0
    }

    /// The cipher of `draw`.
    #[cfg(debug_assertions)]
    fn of_draw(draw: u64) -> Numbering {
        if draw == 0 {
            return Numbering {
                offset: 0,
                keys: [1, 1],
                inverses: [1, 1],
                shift: 31,
            };
        }
        let (first, second) = (mix(draw), mix(!draw));
        let keys = [first as u32 | 1, second as u32 | 1].map(|key| key & (NUMBERS - 1));
        Numbering {
            offset: (first >> 32) as u32 & (NUMBERS - 1),
            keys,
            inverses: keys.map(inverse),
            shift: 16,
        }
    }

    /// The number of the value pushed at `index`.
    ///
    /// # Panics
    ///
    /// Where debug assertions are on, when `index` is 2^31 or more.
    #[must_use]
    pub fn number(self, index: usize) -> usize {
        #[cfg(debug_assertions)]
        {
            let mut number = u32::try_from(index)
                .ok()
                .filter(|index| *index < NUMBERS)
                .expect("a store numbers fewer than 2^31 values");
            number = number.wrapping_add(self.offset);
            for key in self.keys {
                number = number.wrapping_mul(key) & (NUMBERS - 1);
                number ^= number >> self.shift;
            }
            number as usize
        }
        #[cfg(not(debug_assertions))]
        index
    }

    /// The index of the value numbered `number`.
    #[must_use]
    pub fn index(self, number: usize) -> usize {
        #[cfg(debug_assertions)]
        {
            let mut index = number as u32;
            for inverse in [self.inverses[1], self.inverses[0]] {
                index ^= index >> self.shift;
                index = index.wrapping_mul(inverse) & (NUMBERS - 1);
            }
            (index.wrapping_sub(self.offset) & (NUMBERS - 1)) as usize
        }
        #[cfg(not(debug_assertions))]
        number
    }
}

/// `run`, with what it makes on this thread numbered by `draw`.
pub fn numbered<T>(draw: u64, run: impl FnOnce() -> T) -> T {
    #[cfg(debug_assertions)]
    {
        let outer = DRAW.replace(Some(draw));
        let result = run();
        DRAW.set(outer);
        result
    }
    #[cfg(not(debug_assertions))]
    {
        let _ = draw;
        run()
    }
}

/// The draw `numbered` gave the calling thread, for a thread that runs a
/// part of its work to run it under the same (`stack.rs`).
#[derive(Clone, Copy)]
pub(crate) struct Draw {
    #[cfg(debug_assertions)]
    draw: Option<u64>,
}

impl Draw {
    pub(crate) fn of_this_thread() -> Draw {
        Draw {
            #[cfg(debug_assertions)]
            draw: DRAW.get(),
        }
    }

    /// `run`, on this thread, under the draw.
    pub(crate) fn run<T>(self, run: impl FnOnce() -> T) -> T {
        #[cfg(debug_assertions)]
        {
            let outer = DRAW.replace(self.draw);
            let result = run();
            DRAW.set(outer);
            result
        }
        #[cfg(not(debug_assertions))]
        run()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_numbering_is_read_back() {
        for draw in [0, 1, 2, 77, u64::MAX] {
            let numbering = numbered(draw, Numbering::drawn);
            let mut numbers = std::collections::BTreeSet::new();
            for index in (0..5000).chain([(1 << 31) - 1]) {
                let number = numbering.number(index);
                assert!(number < 1 << 31);
                assert_eq!(numbering.index(number), index);
                numbers.insert(number);
            }
            assert_eq!(numbers.len(), 5001, "two values numbered alike");
        }
    }

    #[test]
    #[cfg(debug_assertions)]
    fn two_draws_number_apart() {
        let one = numbered(1, Numbering::drawn);
        let two = numbered(2, Numbering::drawn);
        assert!((0..10).any(|index| one.number(index) != two.number(index)));
        assert!((1..4).any(|index| one.number(index) < one.number(index - 1)));
        assert!((1..4).any(|index| two.number(index) < two.number(index - 1)));
    }
}
