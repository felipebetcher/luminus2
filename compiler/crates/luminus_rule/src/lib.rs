//! The attributes a rule and a computation are written with: a function
//! written with `.await` becomes a coroutine.
//!
//! - `#[answers]` marks the function that answers a question: the
//!   coroutine the engine resumes, registered as the question's rule
//!   (`answers.rs`). `#[rule]` is its former name.
//! - `#[waits]` marks every other function that may wait: a call of it
//!   is a value that runs where it is awaited, on the frame stack of its
//!   run (`call.rs`, `waits.rs`, `luminus_rules::runs`).
//!
//! Both read and write the function's syntax tree with `syn` and
//! `quote`, and report a mistake at the writer's code.
//!
//! Time: O(the tokens of the function), but where `waits.rs` says more.

mod answers;
mod awaits;
mod call;
mod waits;

use proc_macro::TokenStream;

/// The function that answers a question, as the coroutine the engine
/// resumes (`answers.rs`).
#[proc_macro_attribute]
pub fn answers(arguments: TokenStream, item: TokenStream) -> TokenStream {
    answers::answers(arguments.into(), item.into()).into()
}

/// `#[answers]`, by its former name, while rules still use it.
#[proc_macro_attribute]
pub fn rule(arguments: TokenStream, item: TokenStream) -> TokenStream {
    answers::answers(arguments.into(), item.into()).into()
}

/// A function that may wait, as a call that runs where it is awaited
/// (`waits.rs`).
#[proc_macro_attribute]
pub fn waits(arguments: TokenStream, item: TokenStream) -> TokenStream {
    call::waits(arguments.into(), item.into()).into()
}
