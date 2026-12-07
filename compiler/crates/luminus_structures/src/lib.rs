//! The structures every crate of the compiler uses.
//!
//! tidy(costless): the modules of the crate

mod graph;
mod hash;
mod heads;
mod id;
mod integer;
mod intern;
mod lines;
mod map;
mod marks;
mod memo;
mod names;
pub mod natural;
mod part;
mod persistent;
pub mod setting;
mod stack;
mod trailed;

pub use graph::strongly_connected;
pub(crate) use hash::WordBuildHasher;
pub(crate) use hash::WordHasher;
pub use hash::hash_words;
pub use heads::{Heads, Settled, SettledMap};
pub use id::{Id, Table};
pub use integer::{Integer, Rational};
pub use intern::InternTable;
pub use lines::{LineColumn, Lines, find_byte};
pub use map::{Bucket, Entry, Map, OccupiedEntry, Set, VacantEntry};
pub use marks::Marks;
pub use memo::Memo;
pub use names::{Name, Names};
pub use part::Part;
pub use persistent::PersistentMap;
pub use stack::{GrowingStack, Stacks, deeper};
pub use trailed::{Trail, TrailMark, TrailedMap, TrailedRows, Undo};
