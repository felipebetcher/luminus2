//! The code form: the form between the erased copies and LLVM text,
//! first order, monomorphic, SSA with block parameters over scalars
//! (`scratchpad/backend/code_form.md`).
//!
//! A record is its leaves and a variant the scalars of its layout. The
//! form holds no layout: the lowering reads offsets, alignments and
//! scalars from the rules' `Layout` in the erased copies and writes them
//! into instructions as numbers.
//!
//! tidy(costless): the modules of the form

mod builder;
mod function;
mod print;
mod program;
mod types;
mod verify;

pub use builder::{BlockWriter, FunctionBuilder, Reserved, Unwritten};
pub use function::{
    Block, Body, Case, Cases, Comparison, End, Instruction, Operands, Operation, Target, Value,
    Values,
};
pub use print::{text_of_function, text_of_program};
pub use program::{
    Convention, Cycle, Data, Declared, Function, FunctionFacts, Program, Range, ScalarFacts,
    Signature, Symbol,
};
pub use types::{Lanes, MachineType, Precision, Width};
pub use verify::{Check, Refusal};
