//! How a part that calls itself ends (`language/values.md`, How it
//! ends): the measure the checker finds, by one walk with a fuel
//! (`measure.rs`), the fuel and the candidates of the measure (`fuel.rs`),
//! the column or the order every call goes down by (`order.rs`), and a
//! definition of the block walked again with a fuel (`walked_again.rs`);
//! a server loop (`servers.rs`) and a turn that waits (`waits.rs`).
//!
//! Cost: none here; each module states the cost of its part.

pub(crate) mod fuel;
pub(crate) mod measure;
pub(crate) mod order;
pub(crate) mod servers;
pub(crate) mod waits;
pub(crate) mod walked_again;
