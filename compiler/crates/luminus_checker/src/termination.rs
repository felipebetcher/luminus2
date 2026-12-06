//! How a part that calls itself ends (`language/values.md`, How it
//! ends): the measure the checker finds (`measure.rs`), a server loop
//! (`servers.rs`) and a turn that waits (`waits.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod measure;
pub(crate) mod servers;
pub(crate) mod waits;
