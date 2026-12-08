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
//! Time: O(1) for each value, instruction and end, beside copying its
//! operands; `finish` is O(the blocks). Space: the body's tables.

use crate::code::function::{
    Block, Body, Case, Cases, Comparison, End, Instruction, Operands, Operation, Target, Value,
    Values,
};
use crate::code::program::{Convention, Data, Function, Program, Symbol};
use crate::code::types::MachineType;
use luminus_structures::{Id, Table};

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

/// A block reserved and never written, which `finish` refuses.
#[derive(Debug, PartialEq, Eq)]
pub struct Unwritten(pub Id<Block>);

/// Writes the body of a declared function of a program.
pub struct FunctionBuilder<'program> {
    program: &'program Program,
    convention: Convention,
    blocks: Vec<BlockInWork>,
    instructions: Table<Instruction>,
    values: Table<Value>,
    operands: Vec<Id<Value>>,
    cases: Vec<Case>,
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
    pub fn new(program: &'program Program, function: Id<Function>) -> Option<(Self, Reserved)> {
        let declared = program.function(function)?;
        let parameters = program
            .signature_of(declared.signature())?
            .parameters()
            .to_vec();
        let mut builder = Self {
            program,
            convention: declared.convention(),
            blocks: Vec::new(),
            instructions: Table::new(),
            values: Table::new(),
            operands: Vec::new(),
            cases: Vec::new(),
        };
        let entry = builder.reserve(&parameters, None);
        Some((builder, entry))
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
    pub fn open<'builder>(
        &'builder mut self,
        reserved: Reserved,
    ) -> BlockWriter<'builder, 'program> {
        let start = word(self.instructions.len());
        BlockWriter {
            builder: self,
            block: reserved.block,
            start,
        }
    }

    /// The parameters of a block.
    #[must_use]
    pub fn parameters(&self, block: Id<Block>) -> Values {
        self.blocks[block.index()].parameters
    }

    /// The body, every block written.
    ///
    /// # Errors
    ///
    /// The first block reserved and never written.
    pub fn finish(self) -> Result<Body, Unwritten> {
        let mut blocks = Table::new();
        for (index, block) in self.blocks.into_iter().enumerate() {
            let Some((instructions_start, instructions_length, end)) = block.written else {
                return Err(Unwritten(Id::from_index(index)));
            };
            blocks.push(Block {
                parameters: block.parameters,
                instructions_start,
                instructions_length,
                end,
                dominator: block.dominator,
            });
        }
        Ok(Body {
            blocks,
            instructions: self.instructions,
            values: self.values,
            operands: self.operands,
            cases: self.cases,
        })
    }
}

impl BlockWriter<'_, '_> {
    #[must_use]
    pub fn block(&self) -> Id<Block> {
        self.block
    }

    #[must_use]
    pub fn parameters(&self) -> Values {
        self.builder.parameters(self.block)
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

    pub fn undefined(&mut self, machine_type: MachineType) -> Id<Value> {
        self.one(Operation::Undefined(machine_type), machine_type)
    }

    pub fn data_address(&mut self, data: Id<Data>) -> Id<Value> {
        self.one(Operation::DataAddress(data), MachineType::Address)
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

    /// A call of a C symbol, with the results of its signature.
    pub fn call_symbol(&mut self, symbol: Id<Symbol>, arguments: &[Id<Value>]) -> Values {
        let results = self
            .builder
            .program
            .symbol_of(symbol)
            .and_then(|symbol| self.builder.program.signature_of(symbol.signature()))
            .map(|signature| signature.results().to_vec())
            .unwrap_or_default();
        let arguments = self.builder.operands(arguments);
        self.write(Operation::CallSymbol { symbol, arguments }, &results)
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

    pub fn switch(self, value: Id<Value>, cases: &[(u64, Id<Block>)], default: Option<Id<Block>>) {
        let start = word(self.builder.cases.len());
        self.builder
            .cases
            .extend(cases.iter().map(|&(number, block)| Case { number, block }));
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
