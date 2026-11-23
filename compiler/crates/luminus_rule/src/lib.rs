//! The attribute every function that may wait is written with,
//! `#[waits]`: a function written with `.await` becomes a call that runs
//! where it is awaited, on the frame stack of its run (`call.rs`,
//! `waits.rs`, `luminus_rules::runs`). What a function is for is what it
//! is listed as: the engine begins the call of a listed function on a run
//! of its own (`luminus_rules`, `listing.rs`).
//!
//! It reads and writes the function's syntax tree with `syn` and `quote`,
//! and reports a mistake at the writer's code.
//!
//! Time: O(the tokens of the function).

mod awaits;
mod call;
mod waits;

use proc_macro::TokenStream;

/// A function that may wait, as a call that runs where it is awaited
/// (`waits.rs`).
#[proc_macro_attribute]
pub fn waits(arguments: TokenStream, item: TokenStream) -> TokenStream {
    call::waits(arguments.into(), item.into()).into()
}
