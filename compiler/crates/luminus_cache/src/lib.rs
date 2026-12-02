//! What a run keeps for the next: bytes under the hash of a question, on
//! the disk, shared by the threads of a run and by runs at once, under a
//! limit in bytes. The crate knows nothing of the compiler: whoever
//! writes a value says what it cost, and whoever reads verifies what it
//! read.

// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

mod key;
mod store;
mod worth;

#[cfg(test)]
mod tests;

pub use key::{Key, KeyHasher, Steps, Value};
pub use store::{Closed, Dropped, Found, Miss, Read, Store, Written};
