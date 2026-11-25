//! `#[derive(PlacedNowhere)]`: a question or an action about no node of
//! the source (`luminus_rules`, `Placed`). It writes `Placed` for every
//! world, whose place is none, so the run stands at the innermost
//! question or action above it that has one. A type about a node writes
//! its `Placed` by hand, and the listing takes no question or action that
//! writes neither, so none stands nowhere by accident.
//!
//! The expansion names `::luminus_rules`, which every crate that derives
//! it depends on.
//!
//! Time: O(the tokens of the type).

use proc_macro2::TokenStream;
use quote::quote;
use syn::{DeriveInput, parse_quote};

/// The impl of `Placed` for `item`, in every world.
pub(crate) fn derive(item: TokenStream) -> syn::Result<TokenStream> {
    let input: DeriveInput = syn::parse2(item)?;
    let name = &input.ident;
    let (_, arguments, _) = input.generics.split_for_impl();
    let mut generics = input.generics.clone();
    generics.params.push(parse_quote!(World: ?Sized));
    let (generics, _, bounds) = generics.split_for_impl();
    Ok(quote! {
        impl #generics ::luminus_rules::Placed<World> for #name #arguments #bounds {
            fn place(
                self,
                _: &World,
                _: ::luminus_rules::Descriptions<'_>,
            ) -> ::core::option::Option<::luminus_rules::Place> {
                ::core::option::Option::None
            }
        }
    })
}
