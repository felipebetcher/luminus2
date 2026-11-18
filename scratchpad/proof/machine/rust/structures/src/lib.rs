//! The structures every crate of the prototype uses. Each is a wrapper
//! with only the operations the engine needs, so what it does not offer
//! (an order that follows a hash, a value moved once stored) cannot be
//! written.

mod chains;
mod hash;
mod map;
mod queue;
mod table;

pub use chains::{Chains, Link, List};
pub use hash::{Hashed, WordHasher};
pub use map::{Intern, Map, Set};
pub use queue::Queue;
pub use table::{Id, Slots, Table};
