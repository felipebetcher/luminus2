//! The integer types of the library and the values at their edges,
//! which the checks of the rows give.

use crate::written::int;
use luminus_copies::CType;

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
