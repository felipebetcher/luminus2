//! The machine types of the code form (`scratchpad/backend/code_form.md`,
//! 1, Types).
//!
//! A value has one machine type. An integer has no sign: the operation
//! that reads it says it, as LLVM does. A byte stays apart from an 8-bit
//! integer, since a byte may be a piece of an address or undefined
//! (`language/memory.md`, Bytes). A condition is what a comparison gives
//! and a branch reads; it is never a leaf of a layout, so never a
//! parameter or a result.
//!
//! Every question asked of a type here is O(1).

/// The width of an integer.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Width {
    Bits8,
    Bits16,
    Bits32,
    Bits64,
}

impl Width {
    #[must_use]
    pub(crate) fn bits(self) -> u32 {
        match self {
            Self::Bits8 => 8,
            Self::Bits16 => 16,
            Self::Bits32 => 32,
            Self::Bits64 => 64,
        }
    }

    /// The highest number the width holds, unsigned.
    #[must_use]
    pub(crate) fn highest(self) -> u64 {
        u64::MAX >> (64 - self.bits())
    }
}

/// The precision of a float.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Precision {
    /// 32 bits, C's `float`.
    Single,
    /// 64 bits, C's `double`.
    Double,
}

/// What a value is in the machine.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MachineType {
    Integer(Width),
    Float(Precision),
    /// Integers of one width side by side, lane 0 lowest.
    Vector {
        lane: Width,
        lanes: u32,
    },
    /// One byte of memory: a number, a piece of an address, or undefined.
    Byte,
    Address,
    /// The address of a function.
    Code,
    /// What a comparison gives and a branch reads.
    Condition,
}

impl MachineType {
    /// The machine type as one word, the same for the same type, for the
    /// hash of a signature.
    #[must_use]
    pub(crate) fn word(self) -> u32 {
        let width = |width: Width| match width {
            Width::Bits8 => 0,
            Width::Bits16 => 1,
            Width::Bits32 => 2,
            Width::Bits64 => 3,
        };
        match self {
            Self::Integer(of) => width(of),
            Self::Byte => 4,
            Self::Address => 5,
            Self::Code => 6,
            Self::Condition => 7,
            Self::Float(Precision::Single) => 8,
            Self::Float(Precision::Double) => 9,
            Self::Vector { lane, lanes } => 16 + (lanes.wrapping_shl(2) | width(lane)),
        }
    }

    /// The bytes of a value of the type in memory, none for a condition,
    /// which is never held there.
    #[must_use]
    pub(crate) fn bytes(self) -> Option<u64> {
        match self {
            Self::Integer(width) => Some(u64::from(width.bits() / 8)),
            Self::Float(Precision::Single) => Some(4),
            Self::Byte => Some(1),
            Self::Float(Precision::Double) | Self::Address | Self::Code => Some(8),
            Self::Vector { lane, lanes } => Some(u64::from(lane.bits() / 8) * u64::from(lanes)),
            Self::Condition => None,
        }
    }
}
