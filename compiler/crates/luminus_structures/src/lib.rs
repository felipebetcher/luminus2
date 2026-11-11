//! The structures every crate of the compiler uses.

mod hash;
mod id;
mod intern;
mod memo;
mod names;

pub use hash::{WordBuildHasher, WordHasher, hash_words};
pub use id::{Id, Table};
pub use intern::InternTable;
pub use memo::Memo;
pub use names::{Name, Names};
