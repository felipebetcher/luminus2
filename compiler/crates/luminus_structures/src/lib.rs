//! The structures every crate of the compiler uses.

mod graph;
mod hash;
mod id;
mod intern;
pub mod integer;
mod lines;
mod marks;
mod memo;
mod names;
pub mod natural;
mod persistent;
mod stack;

pub use graph::strongly_connected;
pub use hash::{WordBuildHasher, WordHasher, hash_words};
pub use id::{Id, Table};
pub use integer::{Integer, Rational};
pub use intern::InternTable;
pub use lines::{LineColumn, Lines, find_byte};
pub use marks::Marks;
pub use memo::Memo;
pub use names::{Name, Names};
pub use persistent::PersistentMap;
pub use stack::{GrowingStack, Stacks, deeper};
