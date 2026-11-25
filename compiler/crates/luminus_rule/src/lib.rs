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
//! `#[derive(Identity)]` gives a structure the equality of its parts'
//! identity and the order by structure of its parts (`identity.rs`).
//! `#[derive(Datum)]` gives a type of one word or two the parts the
//! engine holds it by (`datum.rs`).
//!
//! Time: O(the tokens of the function).

mod awaits;
mod call;
mod datum;
mod identity;
mod waits;

use proc_macro::TokenStream;

/// A function that may wait, as a call that runs where it is awaited
/// (`waits.rs`).
#[proc_macro_attribute]
pub fn waits(arguments: TokenStream, item: TokenStream) -> TokenStream {
    call::waits(arguments.into(), item.into()).into()
}

/// `PartialEq`, `Eq`, `Hash` by the identity of each part, and
/// `ContentOrder` by the variant and then each part in order
/// (`identity.rs`).
#[proc_macro_derive(Identity)]
pub fn identity(item: TokenStream) -> TokenStream {
    identity::derive(item.into())
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}

/// `Datum`: a fieldless enum is its position, a structure of one field
/// the parts of the field, a structure of two fields the pair of their
/// parts (`datum.rs`).
#[proc_macro_derive(Datum)]
pub fn datum(item: TokenStream) -> TokenStream {
    datum::derive(item.into())
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}
