//! The structures every crate of the compiler uses.

// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

mod graph;
mod hash;
mod id;
pub mod integer;
mod intern;
mod lines;
mod map;
mod marks;
mod memo;
mod names;
pub mod natural;
mod persistent;
mod stack;
mod trailed;

pub use graph::strongly_connected;
pub use hash::{WordBuildHasher, WordHasher, hash_words};
pub use id::{Id, Table};
pub use integer::{Integer, Rational};
pub use intern::InternTable;
pub use lines::{LineColumn, Lines, find_byte};
pub use map::{Bucket, Entry, Map, OccupiedEntry, Set, VacantEntry};
pub use marks::Marks;
pub use memo::Memo;
pub use names::{Name, Names};
pub use persistent::PersistentMap;
pub use stack::{GrowingStack, Stacks, deeper};
pub use trailed::{Trail, TrailMark, TrailedMap, TrailedRows, Undo};
