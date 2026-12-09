//! The body of a function of the code form (`scratchpad/backend/code_form.md`,
//! 1 and 2): its blocks and their ends, its instructions, its values and
//! the pool their lists live in, each a flat array indexed by an `Id`.
//!
//! A function is written once, in order, by its builder (`builder.rs`),
//! and is never edited after: so a block's instructions are a contiguous
//! range, and a list of values is a range of one pool, as Cranelift keeps
//! its value lists (`cranelift/codegen/src/ir/dfg.rs`, `ValueListPool`),
//! but with no linked lists, which Cranelift keeps for passes that edit.
//! The end of each block stands beside it, as an end names blocks and a
//! block names no end. Where a value is defined is not stored: the
//! verifier derives it.
//!
//! An operation of integers takes a vector of integers too, lane by lane.
//! The ends and operations are those of the forms lowered so far. An
//! operation of integers is one of the backend's table, as the library
//! states it (`fixed_integers.lus`): no operation guesses a width or a
//! sign, each is in the operation or in its operands' types.
//!
//! An atomic access is one instruction at its order of C11, as the text
//! writes it (`language/compilation.md`, Atomics): the order is the
//! program's, and how the target keeps it is the emitter's
//! (`llvm/atomics.rs`).
//!
//! Space: 24 bytes an instruction, 4 a value, 4 an operand, 20 a block
//! and 32 its end. Every question here is O(1), and a list is read as a
//! slice.

use crate::code::declarations::{CFunctionType, Data, Function, Symbol};
use crate::code::types::{MachineType, Precision, Width};
use luminus_structures::{Id, Table};

/// A value of a function: a parameter of a block or a result of an
/// instruction, defined once.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Value {
    pub(crate) machine_type: MachineType,
}

/// Values numbered one after another: the parameters of a block, the
/// results of an instruction.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Values {
    pub(crate) first: u32,
    pub(crate) count: u32,
}

impl Values {
    pub(crate) fn len(self) -> usize {
        self.count as usize
    }

    pub(crate) fn is_empty(self) -> bool {
        self.count == 0
    }

    /// The value at `place`, from 0.
    #[must_use]
    pub fn get(self, place: usize) -> Option<Id<Value>> {
        (place < self.len()).then(|| Id::from_index(self.first as usize + place))
    }

    pub fn iter(self) -> impl Iterator<Item = Id<Value>> {
        (self.first..self.first + self.count).map(|index| Id::from_index(index as usize))
    }
}

/// A list of values in the pool of operands of a function.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Operands {
    pub(crate) start: u32,
    pub(crate) length: u32,
}

/// A block a jump or a branch goes to, and the arguments it gives its
/// parameters.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Target {
    pub(crate) block: Id<Block>,
    pub(crate) arguments: Operands,
}

impl Target {
    pub(crate) fn block(self) -> Id<Block> {
        self.block
    }
}

/// The cases of a switch in the pool of cases of a function: each a
/// number of the value and the block it goes to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Cases {
    pub(crate) start: u32,
    pub(crate) length: u32,
}

/// The lanes a shuffle takes in the pool of masks of a function: each
/// the place of a lane among those of its two vectors, the first's then
/// the second's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Mask {
    pub(crate) start: u32,
    pub(crate) length: u32,
}

/// How a block ends.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum End {
    Jump(Target),
    /// A jump on the number of an integer: to the block of its case, else
    /// to `default`. No target takes an argument, so a block reached from
    /// two cases needs no join of values. With no default, the cases are
    /// every number the value holds: a match of every constructor of a
    /// tag, which the rules laid as those numbers (`code_form.md`, 3, The
    /// facts).
    Switch {
        value: Id<Value>,
        cases: Cases,
        default: Option<Id<Block>>,
    },
    /// The two targets are different blocks.
    Branch {
        condition: Id<Value>,
        then: Target,
        otherwise: Target,
    },
    Return(Operands),
    /// A call of a function of the same cycle, in tail position: a jump
    /// to it, in constant stack.
    TailCall {
        function: Id<Function>,
        arguments: Operands,
    },
    Unreachable,
}

/// How two values are compared. An order reads a sign.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Comparison {
    Equal,
    NotEqual,
    Less { signed: bool },
    LessOrEqual { signed: bool },
}

/// What an arithmetic instruction is given cannot pass its width: the
/// facts `nuw` and `nsw`, each written only where the text of the row the
/// instruction is gives it.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) struct NoWrap {
    /// The result, read unsigned, is the exact result.
    pub(crate) unsigned: bool,
    /// The result, read signed, is the exact result.
    pub(crate) signed: bool,
}

/// An operation of two integers of one width, which gives one of it;
/// `And` and `Or` of two conditions too, which give one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Binary {
    Sum(NoWrap),
    Difference(NoWrap),
    Product(NoWrap),
    /// Rounded towards zero; the divisor is not zero, and not -1 under
    /// the lowest signed value.
    Quotient {
        signed: bool,
    },
    /// Of the sign of the dividend, under the same terms.
    Remainder {
        signed: bool,
    },
    And,
    Or,
    Xor,
    /// By a count below the width.
    ShiftLeft,
    /// By a count below the width; signed keeps the sign.
    ShiftRight {
        signed: bool,
    },
    Minimum {
        signed: bool,
    },
    Maximum {
        signed: bool,
    },
    /// By the count modulo the width.
    RotateLeft,
    RotateRight,
}

/// An operation of one integer, which gives one of its width.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Unary {
    /// Every bit flipped.
    Not,
    CountOnes,
    /// The width where the operand is zero.
    CountLeadingZeros,
    /// The width where the operand is zero.
    CountTrailingZeros,
    SwapBytes,
    ReverseBits,
}

/// An operation of unsigned integers of one width that gives two of it:
/// the low word of its exact result, then the word above it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Wide {
    /// Of two operands.
    Product,
    /// Of two operands and a carry of 0 or 1; the word above is the carry
    /// out.
    SumWithCarry,
    /// The first operand less the second and a borrow of 0 or 1, and the
    /// borrow out, 1 where it is below zero.
    DifferenceWithBorrow,
}

/// An operation of floats of one precision, which gives one of it. None
/// reads the floating-point environment or carries a fact: it rounds to
/// the nearest, ties to even, and gives any NaN where its result is one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Float {
    /// Of two operands.
    Sum,
    Difference,
    Product,
    Quotient,
    /// The first with the sign bit of the second, and its other bits.
    CopySign,
    /// Of one operand. A negation and an absolute value change the sign
    /// bit and no other, of a NaN too.
    Negation,
    Absolute,
    SquareRoot,
    /// Of three: the first times the second plus the third, rounded once.
    FusedMultiplyAdd,
}

impl Float {
    /// How many operands it takes.
    pub(crate) fn operands(self) -> usize {
        match self {
            Self::Negation | Self::Absolute | Self::SquareRoot => 1,
            Self::Sum | Self::Difference | Self::Product | Self::Quotient | Self::CopySign => 2,
            Self::FusedMultiplyAdd => 3,
        }
    }
}

/// A fold of the lanes of a vector of integers into one integer of its
/// lane, lane 0 first.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Reduction {
    /// Modulo pow2 of the width.
    Sum,
    And,
    Or,
    Xor,
    Minimum {
        signed: bool,
    },
    Maximum {
        signed: bool,
    },
}

/// An operation of two integers of one width whose exact result may
/// pass the width: it gives the result modulo pow2 of the width, then
/// whether the exact result passes the range of its sign.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Overflow {
    Sum,
    Difference,
    Product,
}

/// A class of a float, whatever its sign (`floats.lus`, `class_of`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum FloatClass {
    Nan,
    Infinite,
    Zero,
    Subnormal,
}

/// An order of two floats of one precision (`floats.lus`, The order):
/// each false where either is a NaN, but `NotSame`, which is true there.
/// -0.0 and +0.0 are the same.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum FloatComparison {
    Before,
    BeforeOrSame,
    Same,
    NotSame,
}

/// A memory order of C11 (`language/compilation.md`, Atomics): `.Relaxed`,
/// `.Acquire`, `.Release`, `.AcquireRelease` for `acq_rel` and
/// `.Sequential` for `seq_cst`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Order {
    Relaxed,
    Acquire,
    Release,
    AcquireRelease,
    Sequential,
}

impl Order {
    /// Whether a read that writes nothing admits this order
    /// (`atomic.lus`, `LoadOrder` and `FailureOrder`): it does not release.
    pub(crate) fn admitted_by_a_read(self) -> bool {
        !matches!(self, Self::Release | Self::AcquireRelease)
    }

    /// Whether a store admits this order (`atomic.lus`, `StoreOrder`): it
    /// does not acquire.
    pub(crate) fn admitted_by_a_store(self) -> bool {
        !matches!(self, Self::Acquire | Self::AcquireRelease)
    }
}

/// What an update in place writes, from what the cell held and the
/// operand, modulo pow2 of the width (`atomic.lus`, `ReadModifyWrite`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Update {
    Add,
    Subtract,
    Or,
    And,
}

/// What an instruction does. Its results are the instruction's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Operation {
    /// An integer or a byte of these bits.
    Constant {
        machine_type: MachineType,
        bits: u64,
    },
    /// The address of an object of the program's data.
    DataAddress(Id<Data>),
    /// A value no path defines: a slot of a variant the constructor in
    /// hand does not write. LLVM's `poison`.
    Undefined(MachineType),
    /// `chosen` where the condition holds, else `other`: a scalar of any
    /// type but a condition.
    Choose {
        condition: Id<Value>,
        chosen: Id<Value>,
        other: Id<Value>,
    },
    Compare {
        comparison: Comparison,
        left: Id<Value>,
        right: Id<Value>,
    },
    /// Its result is a condition.
    CompareFloats {
        comparison: FloatComparison,
        left: Id<Value>,
        right: Id<Value>,
    },
    /// A call of a function of the program, with its results.
    Call {
        function: Id<Function>,
        arguments: Operands,
    },
    /// A call of a C function.
    CallSymbol {
        symbol: Id<Symbol>,
        arguments: Operands,
    },
    /// The code address of a function of the program, an entry C calls.
    FunctionAddress(Id<Function>),
    /// The code address of a C function the program declares.
    SymbolAddress(Id<Symbol>),
    /// A call through a code address, of a C function of that type.
    CallCode {
        callee: Id<Value>,
        c_type: Id<CFunctionType>,
        arguments: Operands,
    },
    Binary {
        operation: Binary,
        left: Id<Value>,
        right: Id<Value>,
    },
    Unary {
        operation: Unary,
        operand: Id<Value>,
    },
    /// An integer at another width: cut, or extended by the sign of the
    /// operand where `signed`. A cut drops nothing of the value where
    /// `no_wrap` says so.
    Convert {
        operand: Id<Value>,
        to: Width,
        signed: bool,
        no_wrap: NoWrap,
    },
    /// Its operands, two or three, in the pool.
    Wide { operation: Wide, operands: Operands },
    /// Its results are the word modulo pow2 of the width, then a
    /// condition, true where the exact result is outside the range of
    /// the sign.
    Overflowing {
        operation: Overflow,
        signed: bool,
        left: Id<Value>,
        right: Id<Value>,
    },
    /// Its result is a condition, true where the float is of the class.
    FloatClass {
        class: FloatClass,
        operand: Id<Value>,
    },
    /// The same bits at another type of their size: a byte and an
    /// integer of 8 bits.
    Bits { operand: Id<Value>, to: MachineType },
    /// The number of an address, an integer of 64 bits.
    NumberOfAddress(Id<Value>),
    /// The address an integer of 64 bits is the number of, of the
    /// allocation whose address was exposed at it: LLVM's `inttoptr`.
    AddressOfNumber(Id<Value>),
    /// A byte or an integer that is some fixed value of its type where
    /// the operand is undefined, and the operand otherwise: LLVM's
    /// `freeze`.
    Freeze(Id<Value>),
    /// Its operands, as many as the operation takes, in the pool.
    Float {
        operation: Float,
        operands: Operands,
    },
    /// The float nearest an integer, a tie to the even one.
    FloatOfInteger {
        operand: Id<Value>,
        to: Precision,
        signed: bool,
    },
    /// A float rounded towards zero, saturated at the ends of the range
    /// of the integer, and zero of a NaN.
    IntegerOfFloat {
        operand: Id<Value>,
        to: Width,
        signed: bool,
    },
    /// A float at another precision: exact where it widens, rounded to
    /// the nearest where it narrows.
    FloatOfFloat { operand: Id<Value>, to: Precision },
    /// A vector of `lanes` lanes, each the operand.
    Splat { operand: Id<Value>, lanes: u32 },
    /// A vector of a lane for each place of the mask, the lane of the
    /// two vectors it names, of one type; `shufflevector`.
    Shuffle {
        left: Id<Value>,
        right: Id<Value>,
        mask: Mask,
    },
    /// The lane of a vector at an index of 64 bits below its count.
    Extract { vector: Id<Value>, index: Id<Value> },
    /// A vector with the lane at an index below its count made the value.
    Insert {
        vector: Id<Value>,
        value: Id<Value>,
        index: Id<Value>,
    },
    /// The mask of a comparison of two vectors, lane by lane: every bit of
    /// a lane set where it holds, and none where it does not.
    Mask {
        comparison: Comparison,
        left: Id<Value>,
        right: Id<Value>,
    },
    /// Each lane of `chosen` where the top bit of the lane of `mask` is
    /// set, and of `other` where it is clear.
    Select {
        mask: Id<Value>,
        chosen: Id<Value>,
        other: Id<Value>,
    },
    Reduce {
        reduction: Reduction,
        vector: Id<Value>,
    },
    /// The integer at an address, read at once, at an order that does
    /// not release.
    AtomicLoad {
        address: Id<Value>,
        machine_type: MachineType,
        order: Order,
    },
    /// An integer written at an address at once, at an order that does
    /// not acquire.
    AtomicStore {
        address: Id<Value>,
        value: Id<Value>,
        order: Order,
    },
    /// `desired` written at an address where it holds `expected`, at
    /// once: its results are the integer it held and whether it held
    /// `expected`. A read that fails is at `failure`, which does not
    /// release.
    CompareExchange {
        address: Id<Value>,
        expected: Id<Value>,
        desired: Id<Value>,
        success: Order,
        failure: Order,
    },
    /// The integer at an address updated by `by`, at once: its result is
    /// the integer it held.
    AtomicUpdate {
        update: Update,
        address: Id<Value>,
        by: Id<Value>,
        order: Order,
    },
    /// A fence at an order that is not `.Relaxed`, which is no step.
    Fence(Order),
    /// The scalar at an address, which `align` divides; `volatile`
    /// where it is kept as written, none dropped, merged or moved over
    /// another volatile access (`device.read`).
    Load {
        address: Id<Value>,
        machine_type: MachineType,
        align: u32,
        volatile: bool,
    },
    /// A scalar written at an address, which `align` divides; `volatile`
    /// as a load is (`device.write`).
    Store {
        address: Id<Value>,
        value: Id<Value>,
        align: u32,
        volatile: bool,
    },
    /// The address `bytes` past `base`, in the object `base` is in: a
    /// field step.
    Offset { base: Id<Value>, bytes: u64 },
    /// The address of the cell `index` of an array of cells of `size`
    /// bytes at `base`, in the array.
    Element {
        base: Id<Value>,
        index: Id<Value>,
        size: u64,
    },
    /// The address `bytes` past `base`, modulo 2^64, in the allocation of
    /// `base` though it may lie outside the object.
    Step { base: Id<Value>, bytes: Id<Value> },
    /// The address of a cell of the frame of `size` bytes, which `align`
    /// divides: one cell, made once on entry, whatever path reaches it.
    Slot { size: u64, align: u32 },
    /// The stack pointer, which `StackRestore` takes back: where a block
    /// that holds a cell of the stack begins (`language/library.md`, The
    /// stack).
    StackSave,
    /// The address of `bytes` bytes of the stack, which `align` divides,
    /// made where it runs and kept until the stack pointer is restored
    /// to one saved before it: `alloca`.
    StackCells { bytes: Id<Value>, align: u32 },
    /// The stack pointer set back to `saved`, which a `StackSave` gave:
    /// every cell of the stack made since is gone.
    StackRestore { saved: Id<Value> },
    /// The `bytes` bytes at `from` copied to `to`, two blocks that do not
    /// overlap, both of which `align` divides: a held value
    /// (`code_form.md`, Held values).
    CopyBlock {
        to: Id<Value>,
        from: Id<Value>,
        bytes: u64,
        align: u32,
    },
    /// `condition` holds wherever this instruction runs: what a proof in
    /// scope says (`language/compilation.md`, Values), `llvm.assume`.
    Assume { condition: Id<Value> },
}

/// What a copy of an instruction into another body gives each value and
/// each list it reads: its own.
pub(crate) trait Renumber {
    fn value(&mut self, value: Id<Value>) -> Id<Value>;
    fn operands(&mut self, operands: Operands) -> Operands;
    fn mask(&mut self, mask: Mask) -> Mask;
}

impl Operation {
    /// The operation reading, for each value and list, the one `into`
    /// gives for it; every other field as it is.
    pub(crate) fn renumbered(self, into: &mut impl Renumber) -> Self {
        match self {
            Self::Constant { .. }
            | Self::DataAddress(_)
            | Self::Undefined(_)
            | Self::FunctionAddress(_)
            | Self::SymbolAddress(_)
            | Self::Fence(_)
            | Self::Slot { .. }
            | Self::StackSave => self,
            Self::StackCells { bytes, align } => Self::StackCells {
                bytes: into.value(bytes),
                align,
            },
            Self::StackRestore { saved } => Self::StackRestore {
                saved: into.value(saved),
            },
            Self::Assume { condition } => Self::Assume {
                condition: into.value(condition),
            },
            Self::CopyBlock {
                to,
                from,
                bytes,
                align,
            } => Self::CopyBlock {
                to: into.value(to),
                from: into.value(from),
                bytes,
                align,
            },
            Self::Choose {
                condition,
                chosen,
                other,
            } => Self::Choose {
                condition: into.value(condition),
                chosen: into.value(chosen),
                other: into.value(other),
            },
            Self::Compare {
                comparison,
                left,
                right,
            } => Self::Compare {
                comparison,
                left: into.value(left),
                right: into.value(right),
            },
            Self::CompareFloats {
                comparison,
                left,
                right,
            } => Self::CompareFloats {
                comparison,
                left: into.value(left),
                right: into.value(right),
            },
            Self::Call {
                function,
                arguments,
            } => Self::Call {
                function,
                arguments: into.operands(arguments),
            },
            Self::CallSymbol { symbol, arguments } => Self::CallSymbol {
                symbol,
                arguments: into.operands(arguments),
            },
            Self::CallCode {
                callee,
                c_type,
                arguments,
            } => Self::CallCode {
                callee: into.value(callee),
                c_type,
                arguments: into.operands(arguments),
            },
            Self::Binary {
                operation,
                left,
                right,
            } => Self::Binary {
                operation,
                left: into.value(left),
                right: into.value(right),
            },
            Self::Unary { operation, operand } => Self::Unary {
                operation,
                operand: into.value(operand),
            },
            Self::Convert {
                operand,
                to,
                signed,
                no_wrap,
            } => Self::Convert {
                operand: into.value(operand),
                to,
                signed,
                no_wrap,
            },
            Self::Wide {
                operation,
                operands,
            } => Self::Wide {
                operation,
                operands: into.operands(operands),
            },
            Self::Overflowing {
                operation,
                signed,
                left,
                right,
            } => Self::Overflowing {
                operation,
                signed,
                left: into.value(left),
                right: into.value(right),
            },
            Self::FloatClass { class, operand } => Self::FloatClass {
                class,
                operand: into.value(operand),
            },
            Self::Bits { operand, to } => Self::Bits {
                operand: into.value(operand),
                to,
            },
            Self::NumberOfAddress(operand) => Self::NumberOfAddress(into.value(operand)),
            Self::AddressOfNumber(operand) => Self::AddressOfNumber(into.value(operand)),
            Self::Freeze(operand) => Self::Freeze(into.value(operand)),
            Self::Float {
                operation,
                operands,
            } => Self::Float {
                operation,
                operands: into.operands(operands),
            },
            Self::FloatOfInteger {
                operand,
                to,
                signed,
            } => Self::FloatOfInteger {
                operand: into.value(operand),
                to,
                signed,
            },
            Self::IntegerOfFloat {
                operand,
                to,
                signed,
            } => Self::IntegerOfFloat {
                operand: into.value(operand),
                to,
                signed,
            },
            Self::FloatOfFloat { operand, to } => Self::FloatOfFloat {
                operand: into.value(operand),
                to,
            },
            Self::Splat { operand, lanes } => Self::Splat {
                operand: into.value(operand),
                lanes,
            },
            Self::Shuffle { left, right, mask } => Self::Shuffle {
                left: into.value(left),
                right: into.value(right),
                mask: into.mask(mask),
            },
            Self::Extract { vector, index } => Self::Extract {
                vector: into.value(vector),
                index: into.value(index),
            },
            Self::Insert {
                vector,
                value: inserted,
                index,
            } => Self::Insert {
                vector: into.value(vector),
                value: into.value(inserted),
                index: into.value(index),
            },
            Self::Mask {
                comparison,
                left,
                right,
            } => Self::Mask {
                comparison,
                left: into.value(left),
                right: into.value(right),
            },
            Self::Select {
                mask,
                chosen,
                other,
            } => Self::Select {
                mask: into.value(mask),
                chosen: into.value(chosen),
                other: into.value(other),
            },
            Self::Reduce { reduction, vector } => Self::Reduce {
                reduction,
                vector: into.value(vector),
            },
            Self::AtomicLoad {
                address,
                machine_type,
                order,
            } => Self::AtomicLoad {
                address: into.value(address),
                machine_type,
                order,
            },
            Self::AtomicStore {
                address,
                value: stored,
                order,
            } => Self::AtomicStore {
                address: into.value(address),
                value: into.value(stored),
                order,
            },
            Self::CompareExchange {
                address,
                expected,
                desired,
                success,
                failure,
            } => Self::CompareExchange {
                address: into.value(address),
                expected: into.value(expected),
                desired: into.value(desired),
                success,
                failure,
            },
            Self::AtomicUpdate {
                update,
                address,
                by,
                order,
            } => Self::AtomicUpdate {
                update,
                address: into.value(address),
                by: into.value(by),
                order,
            },
            Self::Load {
                address,
                machine_type,
                align,
                volatile,
            } => Self::Load {
                address: into.value(address),
                machine_type,
                align,
                volatile,
            },
            Self::Store {
                address,
                value: stored,
                align,
                volatile,
            } => Self::Store {
                address: into.value(address),
                value: into.value(stored),
                align,
                volatile,
            },
            Self::Offset { base, bytes } => Self::Offset {
                base: into.value(base),
                bytes,
            },
            Self::Element { base, index, size } => Self::Element {
                base: into.value(base),
                index: into.value(index),
                size,
            },
            Self::Step { base, bytes } => Self::Step {
                base: into.value(base),
                bytes: into.value(bytes),
            },
        }
    }
}

impl End {
    /// The end reading, for each value and list, the one `into` gives
    /// for it; its blocks as they are.
    pub(crate) fn renumbered<R: Renumber>(self, into: &mut R) -> Self {
        let target = |target: Target, into: &mut R| Target {
            block: target.block,
            arguments: into.operands(target.arguments),
        };
        match self {
            Self::Jump(to) => Self::Jump(target(to, into)),
            Self::Switch {
                value,
                cases,
                default,
            } => Self::Switch {
                value: into.value(value),
                cases,
                default,
            },
            Self::Branch {
                condition,
                then,
                otherwise,
            } => Self::Branch {
                condition: into.value(condition),
                then: target(then, into),
                otherwise: target(otherwise, into),
            },
            Self::Return(returned) => Self::Return(into.operands(returned)),
            Self::TailCall {
                function,
                arguments,
            } => Self::TailCall {
                function,
                arguments: into.operands(arguments),
            },
            Self::Unreachable => Self::Unreachable,
        }
    }

    /// Gives `each` every block the end goes to, a block once for each
    /// case of it; `cases` is the function's pool.
    pub(crate) fn successors(self, cases: &[(u64, Id<Block>)], mut each: impl FnMut(Id<Block>)) {
        match self {
            Self::Jump(to) => each(to.block),
            Self::Switch {
                cases: switched,
                default,
                ..
            } => {
                let start = switched.start as usize;
                for &(_, block) in &cases[start..start + switched.length as usize] {
                    each(block);
                }
                if let Some(default) = default {
                    each(default);
                }
            }
            Self::Branch {
                then, otherwise, ..
            } => {
                each(then.block);
                each(otherwise.block);
            }
            Self::Return(_) | Self::TailCall { .. } | Self::Unreachable => {}
        }
    }
}

/// An instruction: what it does and the values it defines.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Instruction {
    pub(crate) operation: Operation,
    pub(crate) results: Values,
}

impl Instruction {
    pub(crate) fn operation(self) -> Operation {
        self.operation
    }

    pub(crate) fn results(self) -> Values {
        self.results
    }
}

/// A block: its parameters, its instructions, and the block it claims
/// dominates it, none for the entry (`verify.rs`, check 1).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Block {
    pub(crate) parameters: Values,
    pub(crate) instructions_start: u32,
    pub(crate) instructions_length: u32,
    pub(crate) dominator: Option<Id<Block>>,
}

impl Block {
    pub(crate) fn parameters(self) -> Values {
        self.parameters
    }

    pub(crate) fn dominator(self) -> Option<Id<Block>> {
        self.dominator
    }

    /// The instructions of the block, in order.
    pub(crate) fn instructions(self) -> impl Iterator<Item = Id<Instruction>> {
        let start = self.instructions_start as usize;
        (start..start + self.instructions_length as usize).map(Id::from_index)
    }
}

/// The body of a function, finished. The first block is the entry, whose
/// parameters are the function's.
pub struct Body {
    pub(crate) blocks: Table<Block>,
    /// Beside the blocks: the end of each.
    pub(crate) ends: Vec<End>,
    pub(crate) instructions: Table<Instruction>,
    pub(crate) values: Table<Value>,
    pub(crate) operands: Vec<Id<Value>>,
    pub(crate) cases: Vec<(u64, Id<Block>)>,
    pub(crate) masks: Vec<u32>,
}

impl Body {
    pub(crate) fn entry(&self) -> Id<Block> {
        Id::from_index(0)
    }

    pub(crate) fn block_count(&self) -> usize {
        self.blocks.len()
    }

    pub(crate) fn blocks(&self) -> impl Iterator<Item = Id<Block>> {
        (0..self.blocks.len()).map(Id::from_index)
    }

    pub(crate) fn block(&self, block: Id<Block>) -> Block {
        self.blocks[block]
    }

    pub(crate) fn end(&self, block: Id<Block>) -> End {
        self.ends[block.index()]
    }

    pub(crate) fn instruction(&self, instruction: Id<Instruction>) -> Instruction {
        self.instructions[instruction]
    }

    pub(crate) fn machine_type(&self, value: Id<Value>) -> MachineType {
        self.values[value].machine_type
    }

    pub(crate) fn value_count(&self) -> usize {
        self.values.len()
    }

    pub(crate) fn operands(&self, operands: Operands) -> &[Id<Value>] {
        let start = operands.start as usize;
        &self.operands[start..start + operands.length as usize]
    }

    pub(crate) fn cases(&self, cases: Cases) -> &[(u64, Id<Block>)] {
        let start = cases.start as usize;
        &self.cases[start..start + cases.length as usize]
    }

    pub(crate) fn mask(&self, mask: Mask) -> &[u32] {
        let start = mask.start as usize;
        &self.masks[start..start + mask.length as usize]
    }

    /// The blocks an end goes to.
    pub(crate) fn successors(&self, end: End) -> impl Iterator<Item = Id<Block>> + '_ {
        let (first, second, cases) = match end {
            End::Jump(target) => (Some(target.block), None, &[][..]),
            End::Branch {
                then, otherwise, ..
            } => (Some(then.block), Some(otherwise.block), &[][..]),
            End::Switch { cases, default, .. } => (default, None, self.cases(cases)),
            End::Return(_) | End::TailCall { .. } | End::Unreachable => (None, None, &[][..]),
        };
        first
            .into_iter()
            .chain(second)
            .chain(cases.iter().map(|&(_, block)| block))
    }
}
