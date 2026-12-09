//! The code form: the form between the erased copies and LLVM text,
//! first order, monomorphic, SSA with block parameters over scalars
//! (`scratchpad/backend/code_form.md`).
//!
//! A record is its leaves and a variant the scalars of its layout. The
//! form holds no layout: the lowering reads offsets, alignments and
//! scalars from the rules' `Layout` in the erased copies and writes them
//! into instructions as numbers.
//!
//! The modules read down: the machine types, then what a program
//! declares, then a function's body, then the program that holds the
//! bodies; the builder, the verifier and the printer each read those.
//!
//! tidy(costless): the modules of the form

mod builder;
pub(crate) mod c_layout;
pub(crate) mod declarations;
pub(crate) mod function;
mod print;
pub(crate) mod program;
pub(crate) mod types;
mod verify;

pub(crate) use builder::Paused;
pub use builder::{BlockWriter, FunctionBuilder, Reserved, Unfinished};
pub use c_layout::MOST_LEAVES;
pub use declarations::{
    CFunctionType, Convention, Cycle, Declared, Function, FunctionFacts, Range, ScalarFacts, Symbol,
};
pub(crate) use declarations::{HeldParameter, Passed};
pub(crate) use function::{Binary, NoWrap, Unary, Wide};
pub use function::{Comparison, Order, Update};
pub use print::{text_of_function, text_of_program};
pub use program::Program;
pub use types::{MachineType, Precision, Width};
pub use verify::{Check, Refusal, define};
