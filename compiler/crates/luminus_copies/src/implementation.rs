//! How each declared function the copies call runs
//! (`language/compilation.md`, Declared functions): as an instruction of
//! the backend's table, by its row, or as a call of a C symbol.
//!
//! The rows are one closed list, as the roles are (`luminus_names`,
//! `role_table.rs`): a role of the library plays at most one row, and a
//! row is added with the first form the backend lowers it for. Which row
//! a declared function is, or which symbol, is no answer of the rules:
//! the run reads it from the roles and the symbols of its names
//! (`luminus_names`, `outside.rs`, `implementation`), and hands the
//! backend a table of them beside the copies, one for each declared
//! function the copies call.
//!
//! tidy(costless): data, which no algorithm walks here

/// An instruction of the backend's table.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Row {
    /// Writes a text and a newline to standard output: C's `puts`.
    Puts,
    /// Ends the process with a status: C's `exit`.
    Exit,
    /// The address of the bytes of its constant argument, with one zero
    /// after them, in read-only static data: one datum for each distinct
    /// list of bytes of a program.
    TextAddress,
    /// The address of its constant argument laid at its type, in
    /// read-only static data: one datum for each distinct value and
    /// alignment of a program.
    ConstantAddress,
    /// The operations of `fixed_integers.lus`, each of its operands, by
    /// the declaration that plays it, and those of `simd.lus` that are
    /// one of them lane by lane.
    Sum,
    Difference,
    Product,
    Quotient,
    Remainder,
    Minimum,
    Maximum,
    And,
    Or,
    Xor,
    ShiftLeft,
    ShiftRight,
    WrappingSum,
    WrappingDifference,
    WrappingProduct,
    Not,
    CountOnes,
    CountLeadingZeros,
    CountTrailingZeros,
    SwapBytes,
    ReverseBits,
    RotateLeft,
    RotateRight,
    WideProduct,
    SumWithCarry,
    DifferenceWithBorrow,
    Convert,
    WrappingConvert,
    /// The checked forms of `fixed_integers.lus`: `.Ok` of the result
    /// where the operation owes nothing it does not have, else `.Error`.
    CheckedSum,
    CheckedDifference,
    CheckedProduct,
    CheckedQuotient,
    CheckedRemainder,
    CheckedShiftLeft,
    CheckedShiftRight,
    CheckedConvert,
    /// The byte that is a `u8`, and the `u8` of a byte: the same bits.
    ByteOfNumber,
    NumberOfByte,
    /// The value it is given at a type of the same bits, `pack` and
    /// `unpack`: "Each runs, and is nothing at runtime".
    SameBits,
    /// The number of an address, and `==` and `!=` of two: `.Yes` where
    /// their numbers are equal, or are not.
    NumberOfAddress,
    /// The number of an address, given out with the right to make the
    /// address again; and the address made again from that number.
    Expose,
    FromExposed,
    DecideAddressEqual,
    DecideAddressNotEqual,
    /// The decisions of the comparisons of `fixed_integers.lus`: `.Yes`
    /// where the comparison holds.
    DecideLess,
    DecideLessOrEqual,
    DecideEqual,
    DecideNotEqual,
    /// The operations of `floats.lus`, each of its operands, by the
    /// declaration that plays it.
    FloatOfBits,
    BitsOfFloat,
    FloatSum,
    FloatDifference,
    FloatProduct,
    FloatQuotient,
    SquareRoot,
    FusedMultiplyAdd,
    FloatNegation,
    FloatAbsolute,
    CopySign,
    IntegerOfFloat,
    FloatOfInteger,
    FloatOfFloat,
    /// The decisions of the order of `floats.lus`: `.Yes` where it holds.
    DecideBefore,
    DecideBeforeOrSame,
    DecideSame,
    DecideNotSame,
    /// The sign and the classes of `floats.lus`: `.Yes` where the float
    /// has its sign bit set or is of the class.
    IsNegative,
    IsNan,
    IsInfinite,
    IsZero,
    IsSubnormal,
    /// The instructions of `atomic.lus`, each at the order its keys
    /// give, and those over a sequential cell, at `seq_cst`.
    AtomicLoad,
    AtomicStore,
    AtomicCompareExchange,
    AtomicUpdate,
    Fence,
    SequentialLoad,
    SequentialStore,
    SequentialCompareExchange,
    SequentialUpdate,
    /// The operations of `simd.lus` that no operation of an integer
    /// plays lane by lane.
    Splat,
    Shuffle,
    Extract,
    Insert,
    LanesLess,
    LanesEqual,
    Select,
    ReduceSum,
    ReduceAnd,
    ReduceOr,
    ReduceXor,
    ReduceMinimum,
    ReduceMaximum,
    /// The accesses of `memory.lus` at the layout of their `Type`
    /// argument (`Declared::types`): a read, a move out and a write of a
    /// cell, the same at an index of an array, the cell of a local with
    /// an address, and the address of the cell at an index.
    Read,
    MoveOut,
    Write,
    ReadAt,
    MoveOutAt,
    WriteAt,
    Cell,
    /// The cell of a local of an array whose length is known when the
    /// program runs, on the stack: `alloca`.
    Alloca,
    Index,
    /// The address of a range of an array, an addition like `Index`; the
    /// address at another number of the allocation of an address; and an
    /// address as one of another type, which is no instruction.
    Slice,
    WithAddress,
    Retype,
    /// The address of a record from that of its first field, given back:
    /// no instruction.
    Outer,
    /// The size and the alignment of the type, as constants.
    SizeWord,
    AlignWord,
    /// The heap: `malloc` of one cell and of an array, `realloc`, `free`
    /// of a cell, of an array and of what C gave, and `memmove` of an
    /// array.
    Allocate,
    AllocateArray,
    ResizeArray,
    Deallocate,
    DeallocateArray,
    DeallocateLibc,
    MoveArray,
    /// The loads and stores of `simd.lus`: the lanes of a vector from the
    /// cells of an array at an index on, at the alignment of a lane or,
    /// where `aligned`, of the vector.
    LoadLanes,
    LoadLanesAligned,
    StoreLanes,
    StoreLanesAligned,
    /// The rows of `bytes.lus` over `count` bytes: `memcpy`, and a load,
    /// a `freeze` and a store of each byte.
    CopyBytes,
    FreezeBytes,
    /// `spawn` and `join` of `threads.lus`: a thread of `pthread_create`
    /// on a block from `malloc`, and `pthread_join` of it.
    Spawn,
    Join,
    /// `read` and `write` of `device.lus`: a volatile load and a volatile
    /// store of a cell at the layout of their `Type` argument.
    DeviceRead,
    DeviceWrite,
    /// `resolve` of `prophecy.lus`: nothing, its value read by no
    /// instruction and its result erased.
    Resolve,
}

/// How a declared function runs.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Implementation {
    Row(Row),
    /// A call of the C function the linker knows by these bytes.
    Symbol(Vec<u8>),
}
