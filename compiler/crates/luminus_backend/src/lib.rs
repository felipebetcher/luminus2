//! Erasure and code: the code form (`code`), made from the erased copies
//! (`lower`), and written as LLVM text (`llvm`) for a target (`target.rs`).
//!
//! It takes `Admitted` blocks. What it decides for the target, which no
//! program can observe, is here; what a program observes is
//! `language/compilation.md`.
//!
//! - A value of more than 4096 leaves, as an array, a record or a variant,
//!   a variant with no tag and a variant one of whose constructors holds
//!   such an array are held in memory and passed by their address. A
//!   function gives one back into a slot its caller passes, as C's `sret`.
//!   A block is copied into another only where one of the two is written
//!   while the other is still read.
//! - An instruction over a sequential cell is at `seq_cst`. On arm64 an
//!   instruction that writes it is followed by `dmb ish` and one that reads
//!   it is preceded by `dmb ishld`. A read whose order does not acquire
//!   never passes a later store: on Arm, POWER and RISC-V a branch on the
//!   value read follows it.
//! - What the checker proved of the accesses of a `Pointer` parameter, the
//!   backend tells LLVM as `noalias`, `readonly`, `dereferenceable` and
//!   `nonnull`. None changes what a program means, and `luminus build
//!   --no-attributes` drops them.
//! - A type is laid out by the rules' `layout` alone, which the backend
//!   reads from the erased copies. What finds a wrong layout is `clang`:
//!   the offsets and sizes of each type a C program can name are compared
//!   with what `clang` gives them, on each target.
//!
//! tidy(costless): what the backend decides for the target, and its modules

pub mod code;
pub mod llvm;
pub mod lower;
pub mod target;
