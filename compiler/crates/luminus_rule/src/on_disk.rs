//! `#[derive(OnDisk)]`: a type written as bytes and read back
//! (`luminus_structures`, `disk.rs`). A structure is its fields in the
//! order written; an enum the position of its variant in the declaration,
//! as a `u32`, then the fields of the variant in order.
//!
//! A type parameter is bound by `OnDisk`, and a field type never is, as
//! in `content_order.rs`.
//!
//! The expansion names `::luminus_structures`, which every crate that
//! derives it depends on.
//!
//! Time: O(the tokens of the type).

use proc_macro2::{Span, TokenStream};
use quote::quote;
use syn::{Data, DeriveInput, Fields, parse_quote};

use crate::identity::pattern;

/// The impl of `OnDisk` for `item`.
pub(crate) fn derive(item: TokenStream) -> syn::Result<TokenStream> {
    let mut input: DeriveInput = syn::parse2(item)?;
    for parameter in input.generics.type_params_mut() {
        parameter
            .bounds
            .push(parse_quote!(::luminus_structures::OnDisk));
    }
    let name = &input.ident;
    let (generics, arguments, bounds) = input.generics.split_for_impl();
    let (write, read) = match &input.data {
        Data::Struct(data) => {
            let (pattern, names) = pattern(quote!(Self), &data.fields, "part");
            let read = made(quote!(Self), &data.fields);
            (
                quote! { let #pattern = self; #(::luminus_structures::OnDisk::write(#names, out);)* },
                read,
            )
        }
        Data::Enum(data) => {
            let mut write_arms = TokenStream::new();
            let mut read_arms = TokenStream::new();
            for (position, variant) in data.variants.iter().enumerate() {
                let case = &variant.ident;
                let position = u32::try_from(position).expect("fewer than 2^32 variants");
                let (pattern, names) = pattern(quote!(Self::#case), &variant.fields, "part");
                write_arms.extend(quote! {
                    #pattern => {
                        ::luminus_structures::OnDisk::write(&#position, out);
                        #(::luminus_structures::OnDisk::write(#names, out);)*
                    }
                });
                let made = made(quote!(Self::#case), &variant.fields);
                read_arms.extend(quote! { #position => { #made } });
            }
            if data.variants.is_empty() {
                (
                    quote! { let _ = out; match *self {} },
                    quote! { let _ = input; Err(::luminus_structures::Damaged("a value of a type with none")) },
                )
            } else {
                (
                    quote! { match self { #write_arms } },
                    quote! {
                        match <u32 as ::luminus_structures::OnDisk>::read(input)? {
                            #read_arms
                            _ => Err(::luminus_structures::Damaged("a variant no type has")),
                        }
                    },
                )
            }
        }
        Data::Union(_) => {
            return Err(syn::Error::new(
                Span::call_site(),
                "a union has no parts to write",
            ));
        }
    };
    Ok(quote! {
        impl #generics ::luminus_structures::OnDisk for #name #arguments #bounds {
            fn write(&self, out: &mut ::luminus_structures::ByteWriter) {
                #write
            }
            fn read(
                input: &mut ::luminus_structures::ByteReader<'_>,
            ) -> ::core::result::Result<Self, ::luminus_structures::Damaged> {
                #read
            }
        }
    })
}

/// The value `path` makes of its fields, each read in order.
fn made(path: TokenStream, fields: &Fields) -> TokenStream {
    let read = quote! { ::luminus_structures::OnDisk::read(input)? };
    match fields {
        Fields::Named(named) => {
            let parts = named.named.iter().map(|field| {
                let field = field.ident.as_ref().expect("a named field");
                quote! { #field: #read }
            });
            quote! { Ok(#path { #(#parts),* }) }
        }
        Fields::Unnamed(unnamed) => {
            let parts = unnamed.unnamed.iter().map(|_| read.clone());
            quote! { Ok(#path ( #(#parts),* )) }
        }
        Fields::Unit => quote! { Ok(#path) },
    }
}
