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

/// The width of an integer or of a vector's lane.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Width {
    Bits8,
    Bits16,
    Bits32,
    Bits64,
}

impl Width {
    #[must_use]
    pub fn bits(self) -> u32 {
        match self {
            Self::Bits8 => 8,
            Self::Bits16 => 16,
            Self::Bits32 => 32,
            Self::Bits64 => 64,
        }
    }

    /// The highest number the width holds, unsigned.
    #[must_use]
    pub fn highest(self) -> u64 {
        u64::MAX >> (64 - self.bits())
    }
}

/// The precision of a float of IEEE 754.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Precision {
    Single,
    Double,
}

/// The count of a vector's lanes: a power of two from 2 to 64, so its size
/// is one too and every target lays it out the same way
/// (`language/compilation.md`, Layout).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Lanes {
    count: u8,
}

impl Lanes {
    /// The lanes of that count, none where it is not a power of two from
    /// 2 to 64.
    #[must_use]
    pub fn of(count: u32) -> Option<Self> {
        let count = u8::try_from(count).ok()?;
        (count.is_power_of_two() && (2..=64).contains(&count)).then_some(Self { count })
    }

    #[must_use]
    pub fn count(self) -> u32 {
        u32::from(self.count)
    }
}

/// What a value is in the machine.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MachineType {
    Integer(Width),
    Float(Precision),
    Vector {
        lane: Width,
        lanes: Lanes,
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
            Self::Float(Precision::Single) => 4,
            Self::Float(Precision::Double) => 5,
            Self::Byte => 6,
            Self::Address => 7,
            Self::Code => 8,
            Self::Condition => 9,
            Self::Vector { lane, lanes } => 16 | width(lane) << 8 | lanes.count() << 16,
        }
    }
}
