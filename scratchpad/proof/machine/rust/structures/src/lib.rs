//! The structures every crate of the prototype uses. Each is a wrapper
//! with only the operations the engine needs, so what it does not offer
//! (an order that follows a hash, a value moved once stored) cannot be
//! written.

mod chains;
mod column;
mod hash;
mod map;
mod persistent;
mod queue;
mod table;

pub use chains::{Chains, Link, List};
pub use column::Column;
pub use hash::{Hashed, WordHasher};
pub use map::{Intern, Map, Set};
pub use persistent::{Node, Persistent, Root};
pub use queue::Queue;
pub use table::{Id, Slots, Table};
