//! The builder of a function's body (`scratchpad/backend/code_form.md`,
//! 2).
//!
//! One block is open at a time and is written to its end before another
//! opens, so its instructions are a contiguous range. A block that jumps
//! name before it is written is reserved, with its parameters, where its
//! construct begins: the block open there is its claimed dominator, and
//! every jump to it comes from inside the construct (`verify.rs`, check
//! 1). The types hold the shape:
//!
//! - an instruction is written only through the `BlockWriter` of the open
//!   block, which borrows the builder, so two blocks are never open;
//! - a block is opened by consuming its `Reserved`, made once, so it is
//!   written once; ending a block consumes its writer;
//! - a block is reserved only from an open block, which is its dominator,
//!   reserved before it, so a dominator has the smaller index;
//! - the entry's parameters are made from the signature.
//!
//! `finish` refuses a body with a block reserved and never written. What
//! the types cannot carry is the verifier's (`verify.rs`): the types of
//! operands, which hang on values made anywhere in the function; whether
//! a claimed dominator dominates, which hangs on every jump to the block;
//! and whether an id is of this program.
//!
//! A tail call is written where the return is: a return of exactly the
//! results of the call just before it, to a function of the same cycle,
//! is that call in tail position. So the rule reads the form after
//! erasure, with every cast and erased field gone.
//!
//! A call whose result is switched on is put in place where `finish`
//! reads the whole body (`in_place.rs`), by the same reading.
//!
//! An address stepped from another by a constant keeps the address it is
//! first stepped from and the bytes in all, so two of one place are
//! known one (`place_of`), whichever block stepped them.
//!
//! Time: O(1) for each value, instruction and end, beside copying its
//! operands; `finish` is O(the blocks), beside the calls it puts in
//! place. Space: the body's tables, and an entry for each address
//! stepped by a constant.

use crate::code::declarations::{CFunctionType, Convention, Data, Function, HeldParameter, Symbol};
use crate::code::function::{
    Binary, Block, Cases, Comparison, End, Float, FloatClass, FloatComparison, Instruction, Mask,
    NoWrap, Operands, Operation, Order, Overflow, Reduction, Target, Unary, Update, Value, Values,
    Wide,
};
use crate::code::program::Program;
use crate::code::types::{MachineType, Precision, Width};
use luminus_structures::{Id, Map, Table};

mod in_place;

/// A block reserved and not written yet. Opening it consumes it.
#[must_use]
pub struct Reserved {
    block: Id<Block>,
}

impl Reserved {
    /// The block, for the jumps that go to it.
    #[must_use]
    pub fn block(&self) -> Id<Block> {
        self.block
    }
}

/// A block as the builder holds it: written once its end is.
struct BlockInWork {
    parameters: Values,
    dominator: Option<Id<Block>>,
    /// The start and the length of its instructions, and its end.
    written: Option<(u32, u32, End)>,
}

/// The open block, set aside while its writer is not held: a walk that
/// keeps its place in a stack of work takes the block up again with
/// `resume`. No other block opens while one is set aside.
#[must_use]
pub(crate) struct Paused {
    block: Id<Block>,
    start: u32,
}

/// Why `finish` gives no body.
#[derive(Debug, PartialEq, Eq)]
pub enum Unfinished {
    /// A block reserved and never written.
    Unwritten(Id<Block>),
    /// A body copied in place is not as its plan read it, which a
    /// verified body cannot be.
    NotAsPlanned(&'static str),
}

/// Writes the body of a declared function of a program.
pub struct FunctionBuilder<'program> {
    program: &'program mut Program,
    convention: Convention,
    /// The parameters of the function passed as blocks.
    held: Vec<HeldParameter>,
    blocks: Vec<BlockInWork>,
    instructions: Table<Instruction>,
    values: Table<Value>,
    operands: Vec<Id<Value>>,
    cases: Vec<(u64, Id<Block>)>,
    masks: Vec<u32>,
    /// Each address made by stepping another by a constant, with the
    /// address it is first stepped from and the bytes in all.
    offsets: Map<Id<Value>, (Id<Value>, u64)>,
    /// The block open or set aside, until its end is written.
    open: Option<Id<Block>>,
}

/// The one open block of a builder.
pub struct BlockWriter<'builder, 'program> {
    builder: &'builder mut FunctionBuilder<'program>,
    block: Id<Block>,
    start: u32,
}

fn word(count: usize) -> u32 {
    u32::try_from(count).expect("a function holds fewer than 2^32 of anything")
}

impl<'program> FunctionBuilder<'program> {
    /// The builder of the body of `function`, and its entry, whose
    /// parameters are those of its signature; none where the function is
    /// not of the program.
    #[must_use]
    pub fn new(program: &'program mut Program, function: Id<Function>) -> Option<(Self, Reserved)> {
        let declared = program.function(function)?;
        let parameters = program
            .signature_of(declared.signature())?
            .parameters()
            .to_vec();
        let convention = declared.convention();
        let held = declared.held().to_vec();
        let mut builder = Self {
            program,
            convention,
            held,
            blocks: Vec::new(),
            instructions: Table::new(),
            values: Table::new(),
            operands: Vec::new(),
            cases: Vec::new(),
            masks: Vec::new(),
            offsets: Map::default(),
            open: None,
        };
        let entry = builder.reserve(&parameters, None);
        Some((builder, entry))
    }

    /// The parameters of the function passed as blocks, in order.
    pub(crate) fn held(&self) -> &[HeldParameter] {
        &self.held
    }

    fn reserve(&mut self, parameters: &[MachineType], dominator: Option<Id<Block>>) -> Reserved {
        let parameters = self.new_values(parameters);
        let block = Id::from_index(self.blocks.len());
        self.blocks.push(BlockInWork {
            parameters,
            dominator,
            written: None,
        });
        Reserved { block }
    }

    fn new_values(&mut self, types: &[MachineType]) -> Values {
        let first = word(self.values.len());
        for &machine_type in types {
            self.values.push(Value { machine_type });
        }
        Values {
            first,
            count: word(types.len()),
        }
    }

    fn operands(&mut self, values: &[Id<Value>]) -> Operands {
        let start = word(self.operands.len());
        self.operands.extend_from_slice(values);
        Operands {
            start,
            length: word(values.len()),
        }
    }

    /// Opens a reserved block, the one block open until its writer ends it.
    ///
    /// # Panics
    ///
    /// Where a block set aside is not ended: its instructions would not
    /// be one range.
    pub fn open<'builder>(
        &'builder mut self,
        reserved: Reserved,
    ) -> BlockWriter<'builder, 'program> {
        assert!(self.open.is_none(), "a block opened while another is open");
        self.open = Some(reserved.block);
        let start = word(self.instructions.len());
        BlockWriter {
            builder: self,
            block: reserved.block,
            start,
        }
    }

    /// A block whose construct began at `dominator`, a block written or
    /// open: reserved where the first jump to it is found, so a block no
    /// jump reaches is never made. The verifier checks the claim.
    pub(crate) fn reserve_under(
        &mut self,
        dominator: Id<Block>,
        parameters: &[MachineType],
    ) -> Reserved {
        self.reserve(parameters, Some(dominator))
    }

    /// The writer of the block set aside.
    pub(crate) fn resume<'builder>(
        &'builder mut self,
        paused: Paused,
    ) -> BlockWriter<'builder, 'program> {
        BlockWriter {
            builder: self,
            block: paused.block,
            start: paused.start,
        }
    }

    fn parameters(&self, block: Id<Block>) -> Values {
        self.blocks[block.index()].parameters
    }
}
impl BlockWriter<'_, '_> {
    #[must_use]
    pub fn parameters(&self) -> Values {
        self.builder.parameters(self.block)
    }

    /// The block written.
    #[must_use]
    pub(crate) fn block(&self) -> Id<Block> {
        self.block
    }

    /// The type of a value of the function.
    #[must_use]
    pub(crate) fn machine_type(&self, value: Id<Value>) -> MachineType {
        self.builder.values[value].machine_type
    }

    /// Sets the block aside, to be taken up by `resume`.
    pub(crate) fn pause(self) -> Paused {
        Paused {
            block: self.block,
            start: self.start,
        }
    }

    /// A value no path defines.
    pub(crate) fn undefined(&mut self, machine_type: MachineType) -> Id<Value> {
        self.one(Operation::Undefined(machine_type), machine_type)
    }

    /// `chosen` where `condition` holds, else `other`, of their type.
    pub(crate) fn choose(
        &mut self,
        condition: Id<Value>,
        chosen: Id<Value>,
        other: Id<Value>,
    ) -> Id<Value> {
        let machine_type = self.builder.values[chosen].machine_type;
        self.one(
            Operation::Choose {
                condition,
                chosen,
                other,
            },
            machine_type,
        )
    }

    /// A block whose construct begins here: this block is its claimed
    /// dominator.
    pub fn reserve(&mut self, parameters: &[MachineType]) -> Reserved {
        self.builder.reserve(parameters, Some(self.block))
    }

    fn write(&mut self, operation: Operation, results: &[MachineType]) -> Values {
        let results = self.builder.new_values(results);
        self.builder
            .instructions
            .push(Instruction { operation, results });
        results
    }

    fn one(&mut self, operation: Operation, result: MachineType) -> Id<Value> {
        let results = self.write(operation, &[result]);
        Id::from_index(results.first as usize)
    }

    pub fn constant(&mut self, machine_type: MachineType, bits: u64) -> Id<Value> {
        self.one(Operation::Constant { machine_type, bits }, machine_type)
    }

    pub fn data_address(&mut self, data: Id<Data>) -> Id<Value> {
        self.one(Operation::DataAddress(data), MachineType::Address)
    }

    /// The address of the object of these bytes, laid in the program's
    /// data once for each run of bytes (`Program::data`).
    pub(crate) fn address_of_bytes(&mut self, bytes: &[u8], align: u64) -> Id<Value> {
        let data = self.builder.program.data(bytes, align);
        self.data_address(data)
    }

    pub fn compare(
        &mut self,
        comparison: Comparison,
        left: Id<Value>,
        right: Id<Value>,
    ) -> Id<Value> {
        let operation = Operation::Compare {
            comparison,
            left,
            right,
        };
        self.one(operation, MachineType::Condition)
    }

    /// An order of two floats (`Operation::CompareFloats`).
    pub(crate) fn compare_floats(
        &mut self,
        comparison: FloatComparison,
        left: Id<Value>,
        right: Id<Value>,
    ) -> Id<Value> {
        let operation = Operation::CompareFloats {
            comparison,
            left,
            right,
        };
        self.one(operation, MachineType::Condition)
    }

    /// The type of a value of the function, which the operations of
    /// integers give to their results; an integer of no width where it is
    /// none, which the verifier refuses.
    fn type_of(&self, value: Id<Value>) -> MachineType {
        self.builder
            .values
            .get(value)
            .map_or(MachineType::Condition, |value| value.machine_type)
    }

    /// An operation of two integers of one width, which gives one of it.
    pub(crate) fn binary(
        &mut self,
        operation: Binary,
        left: Id<Value>,
        right: Id<Value>,
    ) -> Id<Value> {
        let result = self.type_of(left);
        self.one(
            Operation::Binary {
                operation,
                left,
                right,
            },
            result,
        )
    }

    /// An operation of one integer, which gives one of its width.
    pub(crate) fn unary(&mut self, operation: Unary, operand: Id<Value>) -> Id<Value> {
        let result = self.type_of(operand);
        self.one(Operation::Unary { operation, operand }, result)
    }

    /// An integer at another width (`Operation::Convert`).
    pub(crate) fn convert(
        &mut self,
        operand: Id<Value>,
        to: Width,
        signed: bool,
        no_wrap: NoWrap,
    ) -> Id<Value> {
        let operation = Operation::Convert {
            operand,
            to,
            signed,
            no_wrap,
        };
        self.one(operation, MachineType::Integer(to))
    }

    /// The same bits at another type (`Operation::Bits`).
    pub(crate) fn bits(&mut self, operand: Id<Value>, to: MachineType) -> Id<Value> {
        self.one(Operation::Bits { operand, to }, to)
    }

    /// The number of an address (`Operation::NumberOfAddress`).
    pub(crate) fn number_of_address(&mut self, address: Id<Value>) -> Id<Value> {
        self.one(
            Operation::NumberOfAddress(address),
            MachineType::Integer(Width::Bits64),
        )
    }

    /// The address of a number (`Operation::AddressOfNumber`).
    pub(crate) fn address_of_number(&mut self, number: Id<Value>) -> Id<Value> {
        self.one(Operation::AddressOfNumber(number), MachineType::Address)
    }

    /// The operand fixed where it is undefined (`Operation::Freeze`).
    pub(crate) fn freeze(&mut self, operand: Id<Value>) -> Id<Value> {
        let machine_type = self.type_of(operand);
        self.one(Operation::Freeze(operand), machine_type)
    }

    /// An operation of floats (`Operation::Float`), of the type of its
    /// first operand.
    pub(crate) fn float(&mut self, operation: Float, operands: &[Id<Value>]) -> Id<Value> {
        let result = operands
            .first()
            .map_or(MachineType::Condition, |&first| self.type_of(first));
        let operands = self.builder.operands(operands);
        self.one(
            Operation::Float {
                operation,
                operands,
            },
            result,
        )
    }

    /// The float nearest an integer (`Operation::FloatOfInteger`).
    pub(crate) fn float_of_integer(
        &mut self,
        operand: Id<Value>,
        to: Precision,
        signed: bool,
    ) -> Id<Value> {
        let operation = Operation::FloatOfInteger {
            operand,
            to,
            signed,
        };
        self.one(operation, MachineType::Float(to))
    }

    /// A float as a saturated integer (`Operation::IntegerOfFloat`).
    pub(crate) fn integer_of_float(
        &mut self,
        operand: Id<Value>,
        to: Width,
        signed: bool,
    ) -> Id<Value> {
        let operation = Operation::IntegerOfFloat {
            operand,
            to,
            signed,
        };
        self.one(operation, MachineType::Integer(to))
    }

    /// A float at another precision (`Operation::FloatOfFloat`).
    pub(crate) fn float_of_float(&mut self, operand: Id<Value>, to: Precision) -> Id<Value> {
        self.one(
            Operation::FloatOfFloat { operand, to },
            MachineType::Float(to),
        )
    }

    /// A vector of `lanes` lanes, each the operand (`Operation::Splat`).
    pub(crate) fn splat(&mut self, operand: Id<Value>, lanes: u32) -> Id<Value> {
        let result = match self.type_of(operand) {
            MachineType::Integer(lane) => MachineType::Vector { lane, lanes },
            MachineType::Byte
            | MachineType::Float(_)
            | MachineType::Vector { .. }
            | MachineType::Address
            | MachineType::Code
            | MachineType::Condition => MachineType::Condition,
        };
        self.one(Operation::Splat { operand, lanes }, result)
    }

    /// The lanes of two vectors of one type the mask names, in its order
    /// (`Operation::Shuffle`).
    pub(crate) fn shuffle(
        &mut self,
        (left, right): (Id<Value>, Id<Value>),
        mask: &[u32],
    ) -> Id<Value> {
        let result = match self.type_of(left) {
            MachineType::Vector { lane, .. } => MachineType::Vector {
                lane,
                lanes: word(mask.len()),
            },
            MachineType::Integer(_)
            | MachineType::Byte
            | MachineType::Float(_)
            | MachineType::Address
            | MachineType::Code
            | MachineType::Condition => MachineType::Condition,
        };
        let start = word(self.builder.masks.len());
        self.builder.masks.extend_from_slice(mask);
        let mask = Mask {
            start,
            length: word(mask.len()),
        };
        self.one(Operation::Shuffle { left, right, mask }, result)
    }

    /// A lane of a vector (`Operation::Extract`).
    pub(crate) fn extract(&mut self, vector: Id<Value>, index: Id<Value>) -> Id<Value> {
        let result = match self.type_of(vector) {
            MachineType::Vector { lane, .. } => MachineType::Integer(lane),
            MachineType::Integer(_)
            | MachineType::Byte
            | MachineType::Float(_)
            | MachineType::Address
            | MachineType::Code
            | MachineType::Condition => MachineType::Condition,
        };
        self.one(Operation::Extract { vector, index }, result)
    }

    /// A vector with one lane made a value (`Operation::Insert`).
    pub(crate) fn insert(
        &mut self,
        vector: Id<Value>,
        value: Id<Value>,
        index: Id<Value>,
    ) -> Id<Value> {
        let result = self.type_of(vector);
        self.one(
            Operation::Insert {
                vector,
                value,
                index,
            },
            result,
        )
    }

    /// The mask of a comparison of two vectors (`Operation::Mask`).
    pub(crate) fn mask(
        &mut self,
        comparison: Comparison,
        left: Id<Value>,
        right: Id<Value>,
    ) -> Id<Value> {
        let result = self.type_of(left);
        self.one(
            Operation::Mask {
                comparison,
                left,
                right,
            },
            result,
        )
    }

    /// The lanes a mask picks of two vectors (`Operation::Select`).
    pub(crate) fn select(
        &mut self,
        mask: Id<Value>,
        chosen: Id<Value>,
        other: Id<Value>,
    ) -> Id<Value> {
        let result = self.type_of(chosen);
        self.one(
            Operation::Select {
                mask,
                chosen,
                other,
            },
            result,
        )
    }

    /// A fold of the lanes of a vector (`Operation::Reduce`).
    pub(crate) fn reduce(&mut self, reduction: Reduction, vector: Id<Value>) -> Id<Value> {
        let result = match self.type_of(vector) {
            MachineType::Vector { lane, .. } => MachineType::Integer(lane),
            MachineType::Integer(_)
            | MachineType::Byte
            | MachineType::Float(_)
            | MachineType::Address
            | MachineType::Code
            | MachineType::Condition => MachineType::Condition,
        };
        self.one(Operation::Reduce { reduction, vector }, result)
    }

    /// The integer at an address, read at once (`Operation::AtomicLoad`).
    pub fn atomic_load(
        &mut self,
        address: Id<Value>,
        machine_type: MachineType,
        order: Order,
    ) -> Id<Value> {
        self.one(
            Operation::AtomicLoad {
                address,
                machine_type,
                order,
            },
            machine_type,
        )
    }

    /// An integer written at an address at once
    /// (`Operation::AtomicStore`).
    pub fn atomic_store(&mut self, address: Id<Value>, value: Id<Value>, order: Order) {
        self.write(
            Operation::AtomicStore {
                address,
                value,
                order,
            },
            &[],
        );
    }

    /// A compare and exchange (`Operation::CompareExchange`): the integer
    /// the address held, then whether it held `expected`.
    pub fn compare_exchange(
        &mut self,
        address: Id<Value>,
        expected: Id<Value>,
        desired: Id<Value>,
        success: Order,
        failure: Order,
    ) -> Values {
        let held = self.type_of(expected);
        self.write(
            Operation::CompareExchange {
                address,
                expected,
                desired,
                success,
                failure,
            },
            &[held, MachineType::Condition],
        )
    }

    /// An update in place (`Operation::AtomicUpdate`): the integer the
    /// address held.
    pub fn atomic_update(
        &mut self,
        update: Update,
        address: Id<Value>,
        by: Id<Value>,
        order: Order,
    ) -> Id<Value> {
        let held = self.type_of(by);
        self.one(
            Operation::AtomicUpdate {
                update,
                address,
                by,
                order,
            },
            held,
        )
    }

    /// The scalar at an address (`Operation::Load`).
    pub(crate) fn load(
        &mut self,
        address: Id<Value>,
        machine_type: MachineType,
        align: u32,
    ) -> Id<Value> {
        self.load_kept(address, machine_type, (align, false))
    }

    /// The scalar at an address, volatile where `volatile`
    /// (`Operation::Load`).
    pub(crate) fn load_kept(
        &mut self,
        address: Id<Value>,
        machine_type: MachineType,
        (align, volatile): (u32, bool),
    ) -> Id<Value> {
        self.one(
            Operation::Load {
                address,
                machine_type,
                align,
                volatile,
            },
            machine_type,
        )
    }

    /// A scalar written at an address (`Operation::Store`).
    pub(crate) fn store(&mut self, address: Id<Value>, value: Id<Value>, align: u32) {
        self.store_kept(address, value, (align, false));
    }

    /// A scalar written at an address, volatile where `volatile`
    /// (`Operation::Store`).
    pub(crate) fn store_kept(
        &mut self,
        address: Id<Value>,
        value: Id<Value>,
        (align, volatile): (u32, bool),
    ) {
        self.write(
            Operation::Store {
                address,
                value,
                align,
                volatile,
            },
            &[],
        );
    }

    /// The address `bytes` past `base` (`Operation::Offset`); `base`
    /// itself where `bytes` is 0.
    pub(crate) fn offset(&mut self, base: Id<Value>, bytes: u64) -> Id<Value> {
        if bytes == 0 {
            return base;
        }
        let (root, before) = self.place_of(base);
        let address = self.one(Operation::Offset { base, bytes }, MachineType::Address);
        if let Some(total) = before.checked_add(bytes) {
            self.builder.offsets.insert(address, (root, total));
        }
        address
    }

    /// An address as the address it is first stepped from by constants,
    /// and the bytes in all: two addresses of one place are one.
    pub(crate) fn place_of(&self, address: Id<Value>) -> (Id<Value>, u64) {
        self.builder
            .offsets
            .get(&address)
            .copied()
            .unwrap_or((address, 0))
    }

    /// The address of a cell of an array (`Operation::Element`).
    pub(crate) fn element(&mut self, base: Id<Value>, index: Id<Value>, size: u64) -> Id<Value> {
        self.one(
            Operation::Element { base, index, size },
            MachineType::Address,
        )
    }

    /// An address stepped by a number of bytes (`Operation::Step`).
    pub(crate) fn step(&mut self, base: Id<Value>, bytes: Id<Value>) -> Id<Value> {
        self.one(Operation::Step { base, bytes }, MachineType::Address)
    }

    /// A cell of the frame (`Operation::Slot`).
    pub fn slot(&mut self, size: u64, align: u32) -> Id<Value> {
        self.one(Operation::Slot { size, align }, MachineType::Address)
    }

    /// The stack pointer (`Operation::StackSave`).
    pub(crate) fn stack_save(&mut self) -> Id<Value> {
        self.one(Operation::StackSave, MachineType::Address)
    }

    /// Cells of the stack (`Operation::StackCells`).
    pub(crate) fn stack_cells(&mut self, bytes: Id<Value>, align: u32) -> Id<Value> {
        self.one(Operation::StackCells { bytes, align }, MachineType::Address)
    }

    /// The stack pointer set back (`Operation::StackRestore`).
    pub(crate) fn stack_restore(&mut self, saved: Id<Value>) {
        self.write(Operation::StackRestore { saved }, &[]);
    }

    /// What a proof in scope says holds here (`Operation::Assume`).
    pub(crate) fn assume(&mut self, condition: Id<Value>) {
        self.write(Operation::Assume { condition }, &[]);
    }

    /// A held value's block copied to another (`Operation::CopyBlock`).
    pub(crate) fn copy_block(&mut self, to: Id<Value>, from: Id<Value>, bytes: u64, align: u32) {
        self.write(
            Operation::CopyBlock {
                to,
                from,
                bytes,
                align,
            },
            &[],
        );
    }

    /// A fence (`Operation::Fence`).
    pub fn fence(&mut self, order: Order) {
        self.write(Operation::Fence(order), &[]);
    }

    /// An operation that may pass its width, and whether it does
    /// (`Operation::Overflowing`).
    pub(crate) fn overflowing(
        &mut self,
        operation: Overflow,
        signed: bool,
        left: Id<Value>,
        right: Id<Value>,
    ) -> Values {
        let word = self.type_of(left);
        self.write(
            Operation::Overflowing {
                operation,
                signed,
                left,
                right,
            },
            &[word, MachineType::Condition],
        )
    }

    /// Whether a float is of a class (`Operation::FloatClass`).
    pub(crate) fn float_class(&mut self, class: FloatClass, operand: Id<Value>) -> Id<Value> {
        self.one(
            Operation::FloatClass { class, operand },
            MachineType::Condition,
        )
    }

    /// An operation that gives two words: the low one, then the one above.
    pub(crate) fn wide(&mut self, operation: Wide, operands: &[Id<Value>]) -> Values {
        let word = operands
            .first()
            .map_or(MachineType::Condition, |&first| self.type_of(first));
        let operands = self.builder.operands(operands);
        self.write(
            Operation::Wide {
                operation,
                operands,
            },
            &[word, word],
        )
    }

    /// A call of a function of the program, with the results of its
    /// signature; none where the function is not of the program, which the
    /// verifier refuses.
    pub fn call(&mut self, function: Id<Function>, arguments: &[Id<Value>]) -> Values {
        let results = self
            .builder
            .program
            .function(function)
            .and_then(|declared| self.builder.program.signature_of(declared.signature()))
            .map(|signature| signature.results().to_vec())
            .unwrap_or_default();
        let arguments = self.builder.operands(arguments);
        self.write(
            Operation::Call {
                function,
                arguments,
            },
            &results,
        )
    }

    /// A call of a C symbol, with the results of its signature: none
    /// where it has none, which the verifier refuses.
    pub fn call_symbol(&mut self, symbol: Id<Symbol>, arguments: &[Id<Value>]) -> Values {
        let program = &self.builder.program;
        let results = program
            .symbol_of(symbol)
            .and_then(|symbol| program.c_signature(symbol.c_type()))
            .map(|signature| signature.results().to_vec())
            .unwrap_or_default();
        let arguments = self.builder.operands(arguments);
        self.write(Operation::CallSymbol { symbol, arguments }, &results)
    }

    /// The C type of a function of that prototype, one for each.
    pub(crate) fn c_type(&mut self, prototype: &luminus_copies::Prototype) -> Id<CFunctionType> {
        self.builder.program.c_type(prototype.clone())
    }

    /// The code address of a function, an entry C calls.
    pub fn function_address(&mut self, function: Id<Function>) -> Id<Value> {
        self.one(Operation::FunctionAddress(function), MachineType::Code)
    }

    /// The code address of a C function the program declares.
    pub(crate) fn symbol_address(&mut self, symbol: Id<Symbol>) -> Id<Value> {
        self.one(Operation::SymbolAddress(symbol), MachineType::Code)
    }

    /// A call through a code address of a C function of that type, with
    /// the results of its signature: none where it has none, which the
    /// verifier refuses.
    pub(crate) fn call_code(
        &mut self,
        callee: Id<Value>,
        c_type: Id<CFunctionType>,
        arguments: &[Id<Value>],
    ) -> Values {
        let results = self
            .builder
            .program
            .c_signature(c_type)
            .map(|signature| signature.results().to_vec())
            .unwrap_or_default();
        let arguments = self.builder.operands(arguments);
        self.write(
            Operation::CallCode {
                callee,
                c_type,
                arguments,
            },
            &results,
        )
    }

    fn target(&mut self, (block, arguments): (Id<Block>, &[Id<Value>])) -> Target {
        Target {
            block,
            arguments: self.builder.operands(arguments),
        }
    }

    fn end(self, end: End) {
        let length = word(self.builder.instructions.len()) - self.start;
        self.builder.blocks[self.block.index()].written = Some((self.start, length, end));
        self.builder.open = None;
    }

    /// A jump on the number of `value`: to the block of its case, else to
    /// `default`; with none, the cases are every number `value` holds.
    pub(crate) fn switch(
        self,
        value: Id<Value>,
        cases: &[(u64, Id<Block>)],
        default: Option<Id<Block>>,
    ) {
        let start = word(self.builder.cases.len());
        self.builder.cases.extend_from_slice(cases);
        let cases = Cases {
            start,
            length: word(cases.len()),
        };
        self.end(End::Switch {
            value,
            cases,
            default,
        });
    }

    pub fn jump(mut self, block: Id<Block>, arguments: &[Id<Value>]) {
        let target = self.target((block, arguments));
        self.end(End::Jump(target));
    }

    pub fn branch(
        mut self,
        condition: Id<Value>,
        then: (Id<Block>, &[Id<Value>]),
        otherwise: (Id<Block>, &[Id<Value>]),
    ) {
        let then = self.target(then);
        let otherwise = self.target(otherwise);
        self.end(End::Branch {
            condition,
            then,
            otherwise,
        });
    }

    pub fn unreachable(self) {
        self.end(End::Unreachable);
    }

    /// A call of a function of the same cycle in tail position. `give`
    /// writes it where it finds one; the verifier refuses one to a
    /// function outside the cycle.
    pub fn tail_call(self, function: Id<Function>, arguments: &[Id<Value>]) {
        let arguments = self.builder.operands(arguments);
        self.end(End::TailCall {
            function,
            arguments,
        });
    }

    /// Returns `values`; where they are exactly the results of a call
    /// just before, of a function of this function's cycle, that call is
    /// in tail position and is written as a tail call.
    pub fn give(self, values: &[Id<Value>]) {
        if let Some((function, arguments, results)) = self.call_in_tail_position(values) {
            self.builder
                .instructions
                .truncate(self.builder.instructions.len() - 1);
            if results.first as usize + results.len() == self.builder.values.len() {
                self.builder.values.truncate(results.first as usize);
            }
            self.end(End::TailCall {
                function,
                arguments,
            });
            return;
        }
        let operands = self.builder.operands(values);
        self.end(End::Return(operands));
    }

    /// Returns `values` where a cell of the frame is still live: no call
    /// before the return is in tail position, since it may read the cell.
    pub(crate) fn give_with_cells_live(self, values: &[Id<Value>]) {
        let operands = self.builder.operands(values);
        self.end(End::Return(operands));
    }

    fn call_in_tail_position(
        &self,
        values: &[Id<Value>],
    ) -> Option<(Id<Function>, Operands, Values)> {
        let Convention::Cycle(cycle) = self.builder.convention else {
            return None;
        };
        let last = self.builder.instructions.len().checked_sub(1)?;
        if word(last) < self.start {
            return None;
        }
        let instruction = self.builder.instructions[Id::from_index(last)];
        let Operation::Call {
            function,
            arguments,
        } = instruction.operation
        else {
            return None;
        };
        let callee = self.builder.program.function(function)?;
        let same_cycle = callee.convention() == Convention::Cycle(cycle);
        let given_back = instruction.results.iter().eq(values.iter().copied());
        (same_cycle && given_back).then_some((function, arguments, instruction.results))
    }
}
