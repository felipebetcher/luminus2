//! `#[derive(Identity)]`: the equality of a structure is the identity of
//! its parts (`luminus_structures`, `identity.rs`). It writes
//! `PartialEq`, `Eq` and `Hash`, each part compared with
//! `Identity::identical` and hashed with `Identity::hash_identity`, so a
//! structure that holds a handle with identity and no equality is
//! interned and kept as a key as one with equality is.
//!
//! A part that is a tuple, an `Option`, a `Box<[T]>`, a `Vec<T>` or an
//! array is compared part by part, so its parts need only identity. A
//! type parameter is bound by `Identity`. An enum hashes which case it is
//! before its parts.
//!
//! From the same walk of the fields it writes `ContentOrder`
//! (`luminus_structures`, `content.rs`): the fields in the order written,
//! each by `ContentOrder::content_cmp`, the first that differs deciding;
//! an enum compares the position of its variants in the declaration
//! first. A type parameter is bound by `ContentOrder`, and a field type
//! never is: a bound on `Handle<Node>` inside `Node` sends the trait
//! solver in a circle.
//!
//! The expansion names `::luminus_structures`, which every crate that
//! derives it depends on.
//!
//! Time: O(the tokens of the type).

use proc_macro2::{Span, TokenStream};
use quote::{format_ident, quote};
use syn::{Data, DeriveInput, Fields, GenericArgument, Ident, PathArguments, Type, parse_quote};

/// The four impls for `item`.
pub(crate) fn derive(item: TokenStream) -> syn::Result<TokenStream> {
    let mut input: DeriveInput = syn::parse2(item)?;
    let mut order_generics = input.generics.clone();
    for parameter in order_generics.type_params_mut() {
        parameter
            .bounds
            .push(parse_quote!(::luminus_structures::ContentOrder));
    }
    for parameter in input.generics.type_params_mut() {
        parameter
            .bounds
            .push(parse_quote!(::luminus_structures::Identity));
    }
    let name = &input.ident;
    let (generics, arguments, bounds) = input.generics.split_for_impl();
    let (equal, hash, order) = match &input.data {
        Data::Struct(data) => {
            let (left, left_names) = pattern(quote!(Self), &data.fields, "left");
            let (right, right_names) = pattern(quote!(Self), &data.fields, "right");
            let equal = equalities(&data.fields, &left_names, &right_names);
            let hashes = hashes(&data.fields, &left_names);
            let order = comparisons(&left_names, &right_names);
            (
                quote! { let #left = self; let #right = other; #equal },
                quote! { let #left = self; #hashes },
                quote! { let #left = self; let #right = other; #order },
            )
        }
        Data::Enum(data) => {
            let mut equal_arms = TokenStream::new();
            let mut hash_arms = TokenStream::new();
            let mut order_arms = TokenStream::new();
            let mut position_arms = TokenStream::new();
            for (position, variant) in data.variants.iter().enumerate() {
                let case = &variant.ident;
                let (left, left_names) = pattern(quote!(Self::#case), &variant.fields, "left");
                let (right, right_names) = pattern(quote!(Self::#case), &variant.fields, "right");
                let equal = equalities(&variant.fields, &left_names, &right_names);
                let hashes = hashes(&variant.fields, &left_names);
                equal_arms.extend(quote! { (#left, #right) => { #equal } });
                hash_arms.extend(quote! { #left => { #hashes } });
                let order = comparisons(&left_names, &right_names);
                order_arms.extend(quote! { (#left, #right) => { #order } });
                let any = match &variant.fields {
                    Fields::Named(_) => quote! { Self::#case { .. } },
                    Fields::Unnamed(_) => quote! { Self::#case(..) },
                    Fields::Unit => quote! { Self::#case },
                };
                position_arms.extend(quote! { #any => #position, });
            }
            let (order, equal_rest) = if data.variants.len() > 1 {
                (
                    quote! {
                        let position = |value: &Self| match value { #position_arms };
                        match (self, other) {
                            #order_arms
                            _ => position(self).cmp(&position(other)),
                        }
                    },
                    quote! { _ => false, },
                )
            } else {
                (
                    quote! { match (self, other) { #order_arms } },
                    TokenStream::new(),
                )
            };
            equal_arms.extend(equal_rest);
            (
                quote! { match (self, other) { #equal_arms } },
                quote! {
                    ::core::hash::Hash::hash(&::core::mem::discriminant(self), state);
                    match self { #hash_arms }
                },
                order,
            )
        }
        Data::Union(_) => {
            return Err(syn::Error::new(
                Span::call_site(),
                "a union has no parts to compare",
            ));
        }
    };
    let (order_generics, _, _) = order_generics.split_for_impl();
    Ok(quote! {
        impl #order_generics ::luminus_structures::ContentOrder for #name #arguments #bounds {
            fn content_cmp(
                &self,
                other: &Self,
                contents: &::luminus_structures::Contents<'_>,
            ) -> ::core::cmp::Ordering {
                #order
            }
        }
        impl #generics ::core::cmp::PartialEq for #name #arguments #bounds {
            fn eq(&self, other: &Self) -> bool {
                #equal
            }
        }
        impl #generics ::core::cmp::Eq for #name #arguments #bounds {}
        impl #generics ::core::hash::Hash for #name #arguments #bounds {
            fn hash<H: ::core::hash::Hasher>(&self, state: &mut H) {
                #hash
            }
        }
    })
}

/// The pattern that binds each part of `fields` of `path`, each to a
/// name with `prefix`, and the names.
fn pattern(path: TokenStream, fields: &Fields, prefix: &str) -> (TokenStream, Vec<Ident>) {
    let names: Vec<Ident> = (0..fields.len())
        .map(|index| format_ident!("{prefix}_{index}"))
        .collect();
    let pattern = match fields {
        Fields::Named(named) => {
            let parts = named.named.iter().zip(&names).map(|(field, name)| {
                let field = field.ident.as_ref().expect("a named field");
                quote! { #field: #name }
            });
            quote! { #path { #(#parts),* } }
        }
        Fields::Unnamed(_) => quote! { #path ( #(#names),* ) },
        Fields::Unit => path,
    };
    (pattern, names)
}

/// Every part of the left identical to its part of the right.
fn equalities(fields: &Fields, left: &[Ident], right: &[Ident]) -> TokenStream {
    if left.is_empty() {
        return quote! { true };
    }
    let parts = fields
        .iter()
        .zip(left.iter().zip(right))
        .map(|(field, (left, right))| identical(&field.ty, quote!(#left), quote!(#right)));
    quote! { #((#parts) &&)* true }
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

/// Each part hashed by its identity.
fn hashes(fields: &Fields, names: &[Ident]) -> TokenStream {
    let parts = fields
        .iter()
        .zip(names)
        .map(|(field, name)| hashed(&field.ty, quote!(#name)));
    quote! { #(#parts)* }
}

/// The parts of a type compared part by part: the parts of a tuple, the
/// item of an `Option`, of a list or of an array.
enum Parts<'a> {
    Tuple(Vec<&'a Type>),
    Optional(&'a Type),
    Listed(&'a Type),
    Whole,
}

fn parts(type_: &Type) -> Parts<'_> {
    match type_ {
        Type::Tuple(tuple) if !tuple.elems.is_empty() => Parts::Tuple(tuple.elems.iter().collect()),
        Type::Array(array) => Parts::Listed(&array.elem),
        Type::Path(path) if path.qself.is_none() => {
            let Some(last) = path.path.segments.last() else {
                return Parts::Whole;
            };
            let PathArguments::AngleBracketed(arguments) = &last.arguments else {
                return Parts::Whole;
            };
            let Some(GenericArgument::Type(item)) = arguments.args.first() else {
                return Parts::Whole;
            };
            match last.ident.to_string().as_str() {
                "Option" => Parts::Optional(item),
                "Vec" => Parts::Listed(item),
                "Box" => match item {
                    Type::Slice(slice) => Parts::Listed(&slice.elem),
                    _ => Parts::Whole,
                },
                _ => Parts::Whole,
            }
        }
        _ => Parts::Whole,
    }
}

/// Whether `left` and `right`, references to values of `type_`, are
/// identical.
fn identical(type_: &Type, left: TokenStream, right: TokenStream) -> TokenStream {
    match parts(type_) {
        Parts::Tuple(items) => {
            let lefts: Vec<Ident> = (0..items.len())
                .map(|i| format_ident!("tuple_left_{i}"))
                .collect();
            let rights: Vec<Ident> = (0..items.len())
                .map(|i| format_ident!("tuple_right_{i}"))
                .collect();
            let each = items
                .iter()
                .zip(lefts.iter().zip(&rights))
                .map(|(item, (l, r))| identical(item, quote!(#l), quote!(#r)));
            quote! {{
                let (#(#lefts),*) = #left;
                let (#(#rights),*) = #right;
                #((#each) &&)* true
            }}
        }
        Parts::Optional(item) => {
            let each = identical(item, quote!(left_item), quote!(right_item));
            quote! {
                match (#left, #right) {
                    (Some(left_item), Some(right_item)) => #each,
                    (None, None) => true,
                    _ => false,
                }
            }
        }
        Parts::Listed(item) => {
            let each = identical(item, quote!(left_item), quote!(right_item));
            quote! {
                #left.len() == #right.len()
                    && #left.iter().zip(#right.iter()).all(|(left_item, right_item)| #each)
            }
        }
        Parts::Whole => quote! { ::luminus_structures::Identity::identical(#left, #right) },
    }
}

/// `value`, a reference to a value of `type_`, hashed by its identity.
fn hashed(type_: &Type, value: TokenStream) -> TokenStream {
    match parts(type_) {
        Parts::Tuple(items) => {
            let names: Vec<Ident> = (0..items.len())
                .map(|i| format_ident!("tuple_item_{i}"))
                .collect();
            let each = items
                .iter()
                .zip(&names)
                .map(|(item, name)| hashed(item, quote!(#name)));
            quote! {{
                let (#(#names),*) = #value;
                #(#each)*
            }}
        }
        Parts::Optional(item) => {
            let each = hashed(item, quote!(item));
            quote! {
                match #value {
                    Some(item) => { ::core::hash::Hash::hash(&1u8, state); #each }
                    None => ::core::hash::Hash::hash(&0u8, state),
                }
            }
        }
        Parts::Listed(item) => {
            let each = hashed(item, quote!(item));
            quote! {
                ::core::hash::Hash::hash(&#value.len(), state);
                for item in #value.iter() { #each }
            }
        }
        Parts::Whole => quote! { ::luminus_structures::Identity::hash_identity(#value, state); },
    }
}
