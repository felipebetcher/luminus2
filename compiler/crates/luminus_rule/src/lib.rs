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
//! identity (`identity.rs`). `#[derive(ContentOrder)]` gives it the order
//! by structure of its parts (`content_order.rs`). `#[derive(Datum)]`
//! gives a type that packs into one word the parts the engine holds it
//! by (`datum.rs`). `#[derive(PlacedNowhere)]` says a question or an
//! action stands at no place of the source (`placed_nowhere.rs`).
//! `#[derive(OnDisk)]` writes a type as bytes and reads it back
//! (`on_disk.rs`).
//!
//! Time: O(the tokens of the function).

mod awaits;
mod call;
mod content_order;
mod datum;
mod identity;
mod on_disk;
mod placed_nowhere;
mod waits;

use proc_macro::TokenStream;

/// A function that may wait, as a call that runs where it is awaited
/// (`waits.rs`).
#[proc_macro_attribute]
pub fn waits(arguments: TokenStream, item: TokenStream) -> TokenStream {
    call::waits(arguments.into(), item.into()).into()
}

/// `PartialEq`, `Eq`, `Hash` by the identity of each part
/// (`identity.rs`).
#[proc_macro_derive(Identity)]
pub fn identity(item: TokenStream) -> TokenStream {
    identity::derive(item.into())
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}

/// `ContentOrder` by the variant and then each part in order, the parts
/// after a field marked `#[store]` inside the store it names
/// (`content_order.rs`).
#[proc_macro_derive(ContentOrder, attributes(store))]
pub fn content_order(item: TokenStream) -> TokenStream {
    content_order::derive(item.into())
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}

/// `Placed` with no place, in every world: a question or an action about
/// no node of the source (`placed_nowhere.rs`).
#[proc_macro_derive(PlacedNowhere)]
pub fn placed_nowhere(item: TokenStream) -> TokenStream {
    placed_nowhere::derive(item.into())
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}

/// `Datum`: a fieldless enum is its position, the smallest number that
/// holds it; a structure of no field is `()`, of one field the parts of
/// the field, of two to four fields the tuple of their parts
/// (`datum.rs`).
#[proc_macro_derive(Datum)]
pub fn datum(item: TokenStream) -> TokenStream {
    datum::derive(item.into())
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}

/// `OnDisk`: a structure is its fields in order, an enum the position of
/// its variant and then its fields (`on_disk.rs`).
#[proc_macro_derive(OnDisk)]
pub fn on_disk(item: TokenStream) -> TokenStream {
    on_disk::derive(item.into())
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}
