//! `#[derive(Datum)]`: what a datum is made of, as the engine holds it
//! (`luminus_rules`, `Datum`). It writes `Datum::Parts` and the two
//! functions between a datum and its parts, and nothing else: the word
//! of a datum is read by `luminus_rules` alone, so no code outside it
//! makes a datum from a number.
//!
//! A fieldless enum is its position in the declaration, in the smallest
//! of `u8`, `u16` and `u32` that holds it. A structure of no field is
//! `()`, of one field the parts of that field, of two to four fields the
//! tuple of their parts. Whether the parts fit a word is `Word::BITS` of
//! `Datum::Parts`, which `luminus_rules` checks when the word is made,
//! not this macro. Anything else is refused at the name of the type.
//!
//! A type parameter is bound where a field type mentions it: that field
//! type is a `Datum`. A field that is a datum is never the type itself,
//! so the bound does not loop.
//!
//! The expansion names `::luminus_rules`, which every crate that derives
//! it depends on.
//!
//! Time: O(the tokens of the type).

use proc_macro2::{Ident, TokenStream, TokenTree};
use quote::quote;
use syn::{Data, DeriveInput, Field, Fields, Member, Type, parse_quote};

const REFUSAL: &str = "a datum is a fieldless enum or a structure of at most four fields, \
                       packed in 64 bits: intern a wider one in the world and hold its handle";

/// The impl of `Datum` for `item`.
pub(crate) fn derive(item: TokenStream) -> syn::Result<TokenStream> {
    let mut input: DeriveInput = syn::parse2(item)?;
    let refusal = || syn::Error::new_spanned(&input.ident, REFUSAL);
    let (parts_type, parts, from_parts, field_types) = match &input.data {
        Data::Enum(data)
            if data
                .variants
                .iter()
                .all(|variant| variant.fields.is_empty()) =>
        {
            let (parts_type, parts, from_parts) =
                positions(data.variants.iter().map(|variant| &variant.ident));
            (parts_type, parts, from_parts, Vec::new())
        }
        Data::Struct(data) if data.fields.is_empty() => {
            let build = match &data.fields {
                syn::Fields::Named(_) => quote!(Self {}),
                syn::Fields::Unnamed(_) => quote!(Self()),
                syn::Fields::Unit => quote!(Self),
            };
            (
                quote!(()),
                quote!(let _ = self;),
                quote!(let () = parts; #build),
                Vec::new(),
            )
        }
        Data::Struct(data) if data.fields.len() <= 4 => {
            let fields: Vec<&Field> = data.fields.iter().collect();
            let (parts_type, parts, from_parts) = of_fields(&data.fields, &fields);
            let types = fields.iter().map(|field| field.ty.clone()).collect();
            (parts_type, parts, from_parts, types)
        }
        _ => return Err(refusal()),
    };
    let type_parameters: Vec<Ident> = input
        .generics
        .type_params()
        .map(|parameter| parameter.ident.clone())
        .collect();
    let where_clause = input.generics.make_where_clause();
    for field_type in field_types {
        if mentions(&field_type, &type_parameters) {
            where_clause
                .predicates
                .push(parse_quote!(#field_type: ::luminus_rules::Datum));
        }
    }
    let name = &input.ident;
    let (generics, arguments, bounds) = input.generics.split_for_impl();
    Ok(quote! {
        impl #generics ::luminus_rules::Datum for #name #arguments #bounds {
            type Parts = #parts_type;
            fn parts(self) -> Self::Parts {
                #parts
            }
            fn from_parts(parts: Self::Parts) -> Self {
                #from_parts
            }
        }
    })
}

/// The type of the parts, and the body of `parts` and of `from_parts`,
/// for variants with no field: each is its position, in the smallest
/// number that holds every position.
fn positions<'a>(
    variants: impl ExactSizeIterator<Item = &'a Ident>,
) -> (TokenStream, TokenStream, TokenStream) {
    let count = variants.len();
    let parts_type = if count <= 1 << 8 {
        quote!(u8)
    } else if count <= 1 << 16 {
        quote!(u16)
    } else {
        quote!(u32)
    };
    let mut to_position = TokenStream::new();
    let mut from_position = TokenStream::new();
    for (position, variant) in variants.enumerate() {
        let position = proc_macro2::Literal::usize_unsuffixed(position);
        to_position.extend(quote! { Self::#variant => #position, });
        from_position.extend(quote! { #position => Self::#variant, });
    }
    (
        parts_type,
        quote! { match self { #to_position } },
        quote! {
            match parts {
                #from_position
                _ => panic!("a word this enum did not give"),
            }
        },
    )
}

/// The type of the parts, `parts` and `from_parts` of a structure of the
/// one to four `fields`.
fn of_fields(all: &Fields, fields: &[&Field]) -> (TokenStream, TokenStream, TokenStream) {
    let members: Vec<Member> = fields
        .iter()
        .enumerate()
        .map(|(index, field)| match &field.ident {
            Some(name) => Member::Named(name.clone()),
            None => Member::Unnamed(index.into()),
        })
        .collect();
    let types: Vec<&Type> = fields.iter().map(|field| &field.ty).collect();
    let names: Vec<Ident> = (0..fields.len())
        .map(|index| quote::format_ident!("part_{index}"))
        .collect();
    let part_types: Vec<TokenStream> = types
        .iter()
        .map(|type_| quote! { <#type_ as ::luminus_rules::Datum>::Parts })
        .collect();
    let to_parts: Vec<TokenStream> = types
        .iter()
        .zip(&members)
        .map(|(type_, member)| quote! { <#type_ as ::luminus_rules::Datum>::parts(self.#member) })
        .collect();
    let from_parts: Vec<TokenStream> = types
        .iter()
        .zip(&names)
        .map(|(type_, name)| quote! { <#type_ as ::luminus_rules::Datum>::from_parts(#name) })
        .collect();
    let build = match all {
        Fields::Named(_) => quote! { Self { #(#members: #from_parts),* } },
        _ => quote! { Self(#(#from_parts),*) },
    };
    match fields.len() {
        1 => (
            quote! { #(#part_types)* },
            quote! { #(#to_parts)* },
            quote! { let #(#names)* = parts; #build },
        ),
        _ => (
            quote! { (#(#part_types),*) },
            quote! { (#(#to_parts),*) },
            quote! { let (#(#names),*) = parts; #build },
        ),
    }
}

/// Whether `type_` names one of `parameters`: its tokens read in a loop,
/// each group's kept to read after.
fn mentions(type_: &Type, parameters: &[Ident]) -> bool {
    let mut groups: Vec<TokenStream> = vec![quote!(#type_)];
    while let Some(tokens) = groups.pop() {
        for token in tokens {
            match token {
                TokenTree::Ident(ident) if parameters.contains(&ident) => return true,
                TokenTree::Group(group) => groups.push(group.stream()),
                _ => {}
            }
        }
    }
    false
}
