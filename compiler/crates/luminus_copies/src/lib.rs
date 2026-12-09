//! The erased copies of a build (`language/compilation.md`): each copy
//! that runs, with only what runs left in its body, the declared
//! functions it calls with their C prototypes, and the constants it
//! holds. The walk of copies writes them (`luminus_rules`, `copies/`),
//! the run hands beside them how each declared function runs
//! (`implementation.rs`), and the backend reads them by lookups and
//! decides nothing of what runs.
//!
//! tidy(costless): the modules of the crate

mod c_type;
mod copies;
mod implementation;
mod layouts;
mod prototype;

pub use c_type::CType;
pub use copies::{
    Callee, Copies, Copy, Data, Declared, Fact, GivenBack, List, Magnitude, Node, Owner,
    PrototypeLayouts, RootSymbol, Slot, TypeArgument, ValueParameter,
};
pub use implementation::{Implementation, Row};
pub use layouts::{FieldAt, Fields, Layout, Layouts, Machine, Records, Shape};
pub use prototype::{Crossing, Prototype};
