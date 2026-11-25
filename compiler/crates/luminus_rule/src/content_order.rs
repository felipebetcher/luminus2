//! `#[derive(ContentOrder)]`: the order by structure of a type
//! (`luminus_structures`, `content.rs`). An enum compares the position of
//! its variants in the declaration first; then the fields compare in the
//! order written, each by `ContentOrder::content_cmp`, the first that
//! differs deciding.
//!
//! A type parameter is bound by `ContentOrder`, and a field type never
//! is: a bound on `Handle<Node>` inside `Node` sends the trait solver in
//! a circle.
//!
//! The expansion names `::luminus_structures`, which every crate that
//! derives it depends on.
//!
//! Time: O(the tokens of the type).

use proc_macro2::{Span, TokenStream};
use quote::quote;
use syn::{Data, DeriveInput, Fields, Ident, parse_quote};

use crate::identity::pattern;

/// The impl of `ContentOrder` for `item`.
pub(crate) fn derive(item: TokenStream) -> syn::Result<TokenStream> {
    let mut input: DeriveInput = syn::parse2(item)?;
    for parameter in input.generics.type_params_mut() {
        parameter
            .bounds
            .push(parse_quote!(::luminus_structures::ContentOrder));
    }
    let name = &input.ident;
    let (generics, arguments, bounds) = input.generics.split_for_impl();
    let order = match &input.data {
        Data::Struct(data) => {
            let (left, left_names) = pattern(quote!(Self), &data.fields, "left");
            let (right, right_names) = pattern(quote!(Self), &data.fields, "right");
            let order = comparisons(&left_names, &right_names);
            quote! { let #left = self; let #right = other; #order }
        }
        Data::Enum(data) => {
            let mut order_arms = TokenStream::new();
            let mut position_arms = TokenStream::new();
            for (position, variant) in data.variants.iter().enumerate() {
                let case = &variant.ident;
                let (left, left_names) = pattern(quote!(Self::#case), &variant.fields, "left");
                let (right, right_names) = pattern(quote!(Self::#case), &variant.fields, "right");
                let order = comparisons(&left_names, &right_names);
                order_arms.extend(quote! { (#left, #right) => { #order } });
                let any = match &variant.fields {
                    Fields::Named(_) => quote! { Self::#case { .. } },
                    Fields::Unnamed(_) => quote! { Self::#case(..) },
                    Fields::Unit => quote! { Self::#case },
                };
                position_arms.extend(quote! { #any => #position, });
            }
            if data.variants.len() > 1 {
                quote! {
                    let position = |value: &Self| match value { #position_arms };
                    match (self, other) {
                        #order_arms
                        _ => position(self).cmp(&position(other)),
                    }
                }
            } else {
                quote! { match (self, other) { #order_arms } }
            }
        }
        Data::Union(_) => {
            return Err(syn::Error::new(
                Span::call_site(),
                "a union has no parts to compare",
            ));
        }
    };
    Ok(quote! {
        impl #generics ::luminus_structures::ContentOrder for #name #arguments #bounds {
            fn content_cmp(
                &self,
                other: &Self,
                contents: &::luminus_structures::Contents<'_>,
            ) -> ::core::cmp::Ordering {
                #order
            }
        }
    })
}

/// The parts of the left and of the right compared in order by
/// `ContentOrder`: the first that is not `Equal` decides.
fn comparisons(left: &[Ident], right: &[Ident]) -> TokenStream {
    let mut parts = left.iter().zip(right).map(|(left, right)| {
        quote! { ::luminus_structures::ContentOrder::content_cmp(#left, #right, contents) }
    });
    let Some(first) = parts.next() else {
        return quote! { ::core::cmp::Ordering::Equal };
    };
    quote! { #first #(.then_with(|| #parts))* }
}
