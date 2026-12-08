//! The integer types of the library, the values at their edges, which
//! the checks of the rows give, and a number of the copies.

use crate::written::{Written, int};
use luminus_copies::{CType, Node};
use luminus_structures::Id;

/// An integer type of the library.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Type {
    pub(crate) bytes: u8,
    pub(crate) signed: bool,
}

impl Type {
    pub(crate) fn bits(self) -> u32 {
        u32::from(self.bytes) * 8
    }

    pub(crate) fn lowest(self) -> i128 {
        if self.signed {
            -(1 << (self.bits() - 1))
        } else {
            0
        }
    }

    pub(crate) fn highest(self) -> i128 {
        let bits = if self.signed {
            self.bits() - 1
        } else {
            self.bits()
        };
        (1 << bits) - 1
    }

    pub(crate) fn holds(self, value: i128) -> bool {
        self.lowest() <= value && value <= self.highest()
    }

    pub(crate) fn c(self) -> String {
        format!("{}int{}_t", if self.signed { "" } else { "u" }, self.bits())
    }

    pub(crate) fn c_type(self) -> CType {
        int(self.bytes, self.signed)
    }

    /// The values at the edges of the type.
    pub(crate) fn edges(self) -> Vec<i128> {
        let bits = self.bits();
        let sign = 1i128 << (bits - 1);
        [0, 1, i128::from(bits) - 1, sign - 1, sign, (1 << bits) - 1]
            .into_iter()
            .map(|pattern| {
                if self.signed && pattern >= sign {
                    pattern - (1 << bits)
                } else {
                    pattern
                }
            })
            .collect()
    }
}

pub(crate) fn types() -> Vec<Type> {
    let mut types = Vec::new();
    for bytes in [1, 2, 4, 8] {
        for signed in [false, true] {
            types.push(Type { bytes, signed });
        }
    }
    types
}

/// A number of the copies.
pub(crate) fn integer(written: &mut Written, value: i128) -> Id<Node> {
    let magnitude = value.unsigned_abs();
    let words: Vec<u32> = [magnitude as u32, (magnitude >> 32) as u32]
        .into_iter()
        .take(if magnitude >> 32 == 0 { 1 } else { 2 })
        .collect();
    written.number(value < 0, &words)
}
