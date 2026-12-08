//! The body of a function of the code form (`scratchpad/backend/code_form.md`,
//! 1 and 2): its blocks, instructions, values and the pools their lists
//! live in, each a flat array indexed by an `Id`.
//!
//! A function is written once, in order, by its builder (`builder.rs`),
//! and is never edited after: so a block's instructions are a contiguous
//! range, and a list of values is a range of one pool, as Cranelift keeps
//! its value lists (`cranelift/codegen/src/ir/dfg.rs`, `ValueListPool`),
//! but with no linked lists, which Cranelift keeps for passes that edit.
//! Where a value is defined is not stored: the verifier derives it.
//!
//! Space: about 24 bytes an instruction, 4 a value, 4 an operand, 12 a
//! case and 40 a block. Every question here is O(1), and a list is read
//! as a slice.

use crate::code::program::{Data, Function, Symbol};
use crate::code::types::MachineType;
use luminus_structures::{Id, Table};

/// A value of a function: a parameter of a block or a result of an
/// instruction, defined once.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Value {
    pub(crate) machine_type: MachineType,
}

impl Value {
    #[must_use]
    pub fn machine_type(self) -> MachineType {
        self.machine_type
    }
}

/// Values numbered one after another: the parameters of a block, the
/// results of an instruction.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Values {
    pub(crate) first: u32,
    pub(crate) count: u32,
}

impl Values {
    #[must_use]
    pub fn len(self) -> usize {
        self.count as usize
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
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
pub struct Operands {
    pub(crate) start: u32,
    pub(crate) length: u32,
}

/// A block a jump or a branch goes to, and the arguments it gives its
/// parameters.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Target {
    pub(crate) block: Id<Block>,
    pub(crate) arguments: Operands,
}

impl Target {
    #[must_use]
    pub fn block(self) -> Id<Block> {
        self.block
    }
}

/// A case of a switch: the number it is taken at and the block it goes
/// to, which takes no argument.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Case {
    pub(crate) number: u64,
    pub(crate) block: Id<Block>,
}

impl Case {
    #[must_use]
    pub fn number(self) -> u64 {
        self.number
    }

    #[must_use]
    pub fn block(self) -> Id<Block> {
        self.block
    }
}

/// The cases of a switch, a range of the function's cases.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cases {
    pub(crate) start: u32,
    pub(crate) length: u32,
}

/// How a block ends.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum End {
    Jump(Target),
    /// The two targets are different blocks.
    Branch {
        condition: Id<Value>,
        then: Target,
        otherwise: Target,
    },
    /// No case's block takes an argument: a switch may reach one block
    /// from two cases, and LLVM has one phi entry for each predecessor. A
    /// missing default is unreachable.
    Switch {
        value: Id<Value>,
        cases: Cases,
        default: Option<Id<Block>>,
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

/// What an instruction does. Its results are the instruction's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Operation {
    /// An integer or a byte of these bits.
    Constant {
        machine_type: MachineType,
        bits: u64,
    },
    /// A scalar nothing wrote: LLVM's `poison`. A slot of a variant that
    /// the constructor in hand leaves out is one.
    Undefined(MachineType),
    /// The address of an object of the program's data.
    DataAddress(Id<Data>),
    Compare {
        comparison: Comparison,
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
}

/// An instruction: what it does and the values it defines.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Instruction {
    pub(crate) operation: Operation,
    pub(crate) results: Values,
}

impl Instruction {
    #[must_use]
    pub fn operation(self) -> Operation {
        self.operation
    }

    #[must_use]
    pub fn results(self) -> Values {
        self.results
    }
}

/// A block: its parameters, its instructions, its end, and the block it
/// claims dominates it, none for the entry (`verify.rs`, check 1).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Block {
    pub(crate) parameters: Values,
    pub(crate) instructions_start: u32,
    pub(crate) instructions_length: u32,
    pub(crate) end: End,
    pub(crate) dominator: Option<Id<Block>>,
}

impl Block {
    #[must_use]
    pub fn parameters(self) -> Values {
        self.parameters
    }

    #[must_use]
    pub fn end(self) -> End {
        self.end
    }

    #[must_use]
    pub fn dominator(self) -> Option<Id<Block>> {
        self.dominator
    }

    /// The instructions of the block, in order.
    pub fn instructions(self) -> impl Iterator<Item = Id<Instruction>> {
        let start = self.instructions_start as usize;
        (start..start + self.instructions_length as usize).map(Id::from_index)
    }
}

/// The body of a function, finished. The first block is the entry, whose
/// parameters are the function's.
pub struct Body {
    pub(crate) blocks: Table<Block>,
    pub(crate) instructions: Table<Instruction>,
    pub(crate) values: Table<Value>,
    pub(crate) operands: Vec<Id<Value>>,
    pub(crate) cases: Vec<Case>,
}

impl Body {
    #[must_use]
    pub fn entry(&self) -> Id<Block> {
        Id::from_index(0)
    }

    pub fn blocks(&self) -> impl Iterator<Item = Id<Block>> {
        (0..self.blocks.len()).map(Id::from_index)
    }

    #[must_use]
    pub fn block_count(&self) -> usize {
        self.blocks.len()
    }

    #[must_use]
    pub fn block(&self, block: Id<Block>) -> Block {
        self.blocks[block]
    }

    #[must_use]
    pub fn instruction(&self, instruction: Id<Instruction>) -> Instruction {
        self.instructions[instruction]
    }

    #[must_use]
    pub fn value(&self, value: Id<Value>) -> Value {
        self.values[value]
    }

    #[must_use]
    pub fn value_count(&self) -> usize {
        self.values.len()
    }

    #[must_use]
    pub fn operands(&self, operands: Operands) -> &[Id<Value>] {
        let start = operands.start as usize;
        &self.operands[start..start + operands.length as usize]
    }

    #[must_use]
    pub fn cases(&self, cases: Cases) -> &[Case] {
        let start = cases.start as usize;
        &self.cases[start..start + cases.length as usize]
    }

    /// The blocks an end goes to, the default of a switch last.
    pub fn successors(&self, end: End) -> impl Iterator<Item = Id<Block>> + '_ {
        let (first, second, cases, default) = match end {
            End::Jump(target) => (Some(target.block), None, &[][..], None),
            End::Branch {
                then, otherwise, ..
            } => (Some(then.block), Some(otherwise.block), &[][..], None),
            End::Switch { cases, default, .. } => (None, None, self.cases(cases), default),
            End::Return(_) | End::TailCall { .. } | End::Unreachable => (None, None, &[][..], None),
        };
        first
            .into_iter()
            .chain(second)
            .chain(cases.iter().map(|case| case.block))
            .chain(default)
    }
}
