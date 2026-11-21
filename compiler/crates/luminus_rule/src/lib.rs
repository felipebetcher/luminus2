//! The attribute a rule is written with: a function written with
//! `.await` becomes a coroutine.
//!
//! `#[answers]` marks the function that answers a question: the coroutine
//! the engine resumes, registered as the question's rule (`answers.rs`).
//! `#[rule]` is its former name.
//!
//! It reads and writes the function's syntax tree with `syn` and `quote`,
//! and reports a mistake at the writer's code.
//!
//! Time: O(the tokens of the function).

mod answers;
mod awaits;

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
