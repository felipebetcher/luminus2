//! How a value crosses to C: the C type of its layout, with its floats
//! told apart, since C passes a `float` where it passes no integer
//! (`language/compilation.md`, Declared functions). The rules read it
//! off a layout (`luminus_rules_layout`, `Words::crossing`) and say what
//! of it does not cross (`luminus_rules`, `crossing.rs`); the backend
//! passes a value to C by it.
//!
//! tidy(costless): a type of data, which no algorithm walks here

/// How a value crosses to C.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum CType {
    /// `uintN_t` or `intN_t`, of its bytes.
    Number { bytes: u8, signed: bool },
    /// `unsigned char`.
    Byte,
    /// `float` or `double`, of its bytes.
    Float { bytes: u8 },
    /// A vector of `count` integers of `lane_bytes` each, as the C of
    /// the target passes one of its size: `uint32x4_t` on arm64,
    /// `__m128i` on x86-64.
    Vector {
        lane_bytes: u8,
        count: u64,
        signed: bool,
    },
    /// A pointer, to data or to a function, null or not.
    Address,
    /// `count` of an element in a row, which crosses only inside a struct.
    Array(Box<CType>, u64),
    /// A field at alignment 1, in a packed struct.
    Unaligned(Box<CType>),
    /// A struct of these fields, at the offsets their alignments give.
    Record(Vec<CType>),
    /// The C struct of the layout of a value of several constructors:
    /// the record of each, its bytes, its alignment and the bytes of its
    /// tag, none in the niche shape and with no tag.
    Variant {
        records: Vec<CType>,
        size: u64,
        align: u64,
        tag: u8,
    },
}
