//! What a run keeps for the next: bytes under the hash of a question, on
//! the disk, shared by the threads of a run and by runs at once, under a
//! limit in bytes. The crate knows nothing of the compiler: whoever
//! writes a value says what it cost, and whoever reads verifies what it
//! read.
//!
//! tidy(costless): the modules of the crate

mod key;
mod store;
mod worth;

#[cfg(test)]
mod tests;

pub use key::{Key, KeyHasher, Steps, Value};
pub use store::{Closed, Dropped, Found, Miss, Read, Store, Written};
