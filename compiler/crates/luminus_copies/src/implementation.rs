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
}

/// How a declared function runs.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Implementation {
    Row(Row),
    /// A call of the C function the linker knows by these bytes.
    Symbol(Vec<u8>),
}
