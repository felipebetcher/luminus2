//! `#[waits]`: a function that may wait becomes a call that runs where it
//! is awaited, on the frame stack of its run (`luminus_rules::runs`).
//!
//! `fn f(RECEIVER, PARAMETERS, LISTS) -> R { BODY }` becomes two
//! functions:
//!
//! ```text
//! fn f<'run, ..>(RECEIVER, PARAMETERS, LISTS)
//!     -> Call<for<'call, 'given..> fn(S, Entry<'run, 'call, L>, A, Mark) -> Start<R>, S, A, L>
//! {
//!     Call::new(plain_f, RECEIVER, (PARAMETERS,), (LISTS,))
//! }
//!
//! fn plain_f<'run, 'call, 'given.., ..>(RECEIVER, entry: Entry<'run, 'call, L>, arguments: A, mark: Mark)
//!     -> Start<R>
//! {
//!     let (run, (LISTS,)) = entry.open();
//!     let (PARAMETERS,) = arguments;
//!     begin(run, mark, COROUTINE OF BODY) (`waits.rs`)
//! }
//! ```
//!
//! A call is a value: `f(arguments)` keeps the arguments and runs
//! nothing. `EXPRESSION.await` runs it. `run` is the run's token, which
//! the writer may name.
//!
//! The plain function is a function and not a closure, so a call names
//! no opaque type: a recursive call is a call like any other, whatever the
//! lifetimes of its arguments. It is a sibling of `f` where `f` has a
//! receiver or names `Self`, so in an inherent `impl`; otherwise it is an
//! item inside `f`.
//!
//! What the lifetimes say:
//!
//! - `'run` is the run's, the same for every call of it. Each named
//!   lifetime and type parameter of `f` outlives it: a frame may keep it.
//!   So does `Self` where the receiver is taken by value, with the
//!   lifetimes of its `impl`.
//! - `'call` is the call's own. The plain function is a function for
//!   every `'call`, so no return type can name it: a call cannot return a
//!   list it made (`Values<'call, T>`), nor a value it owns (`Owned<'call,
//!   T>`). A return type that names either is refused at once, with the
//!   reason.
//! - LISTS are the parameters whose type names `Values` or `Owned`. Their
//!   lifetimes are the plain function's own (`'given_` and the
//!   parameter's name), and `Entry` says they outlive `'call`, so a frame
//!   may keep them, and the call cannot store its own lists in them.
//! - A lifetime elided in a parameter is named (`'lent_` and the
//!   parameter's name), with no bound: such a borrow may be of a local of
//!   the caller, which no frame may keep, and the error that refuses it
//!   names it. A lifetime hidden in a path cannot be named, so it is
//!   refused (`elided_lifetimes_in_paths`).
//! - A lifetime elided in R is the one the elision rules give it, named.
//!
//! `impl Trait` in a parameter becomes a named type parameter, so that
//! the types of the call can be written.
//!
//! Time: O(the tokens of the function).

use proc_macro2::{Span, TokenStream, TokenTree};
use quote::{format_ident, quote, quote_spanned};
use syn::visit_mut::{self, VisitMut};
use syn::{
    FnArg, GenericArgument, GenericParam, Ident, ItemFn, Lifetime, Pat, PathArguments, ReturnType,
    Type, TypeParamBound, WherePredicate, parse_quote,
};

use crate::awaits::awaits_in_closures;

pub(crate) fn waits(arguments: TokenStream, item: TokenStream) -> TokenStream {
    if !arguments.is_empty() {
        return syn::Error::new_spanned(arguments, "`#[waits]` takes no arguments")
            .to_compile_error();
    }
    let function: ItemFn = match syn::parse2(item) {
        Ok(function) => function,
        Err(error) => return error.to_compile_error(),
    };
    expand(function).unwrap_or_else(syn::Error::into_compile_error)
}

/// A parameter that is not the receiver: its pattern, and its type as the
/// call writes it and as the plain function writes it.
struct Parameter {
    pattern: Pat,
    called: Type,
    plain: Type,
    name: Ident,
}

fn expand(function: ItemFn) -> syn::Result<TokenStream> {
    let ItemFn {
        attrs,
        vis,
        mut sig,
        block,
        ..
    } = function;
    if let Some(asyncness) = sig.asyncness {
        return Err(syn::Error::new_spanned(
            asyncness,
            "a waiting function is not `async`: `#[waits]` makes it one that may wait",
        ));
    }
    let mut errors = awaits_in_closures(&block).into_iter();
    if let Some(mut first) = errors.next() {
        first.extend(errors);
        return Err(first);
    }
    // The lifetimes are declared at the writer's code, which the errors
    // that name them point at.
    let run = Lifetime::new("'run", sig.ident.span());
    let in_impl = matches!(sig.inputs.first(), Some(FnArg::Receiver(_)))
        || names_self(quote!(#sig))
        || names_self(quote!(#block));
    let mut names = Lifetimes::new(sig.ident.span());
    types_of_impl_trait(&mut sig);
    let mut generics = sig.generics.clone();
    outlive_run(&mut generics, &run);
    // A receiver taken by value is kept by the frame, with the lifetimes
    // of its `impl`, which the function does not declare.
    if let Some(FnArg::Receiver(receiver)) = sig.inputs.first()
        && matches!(
            receiver.kind,
            syn::ReceiverKind::Value | syn::ReceiverKind::Typed(..)
        )
    {
        generics
            .make_where_clause()
            .predicates
            .push(parse_quote!(Self: #run));
    }

    // The receiver, and what the call keeps of it.
    let (receiver, kept): (TokenStream, Type) = match sig.inputs.first_mut() {
        Some(FnArg::Receiver(receiver)) => {
            let kept = match &mut receiver.kind {
                syn::ReceiverKind::Value => parse_quote!(Self),
                syn::ReceiverKind::Reference(_, lifetime, mutability) => {
                    names.parameter = "self".to_owned();
                    names.span = receiver.self_token.span;
                    let named = lifetime.get_or_insert_with(|| names.argument()).clone();
                    parse_quote!(&#named #mutability Self)
                }
                syn::ReceiverKind::Typed(_, ty) => (**ty).clone(),
                _ => {
                    return Err(syn::Error::new_spanned(
                        &*receiver,
                        "a waiting function takes `self`, `&self`, `&mut self` or `self: T`",
                    ));
                }
            };
            (quote!(#receiver), kept)
        }
        _ => (quote!(_: ()), parse_quote!(())),
    };
    let receiver_value = if matches!(sig.inputs.first(), Some(FnArg::Receiver(_))) {
        quote!(self)
    } else {
        quote!(())
    };

    let mut arguments = Vec::new();
    let mut lists = Vec::new();
    // Each parameter in the writer's order: a list, or another argument.
    let mut order: Vec<(bool, usize)> = Vec::new();
    for input in &sig.inputs {
        let FnArg::Typed(typed) = input else {
            continue;
        };
        let mut called = (*typed.ty).clone();
        names.parameter = match &*typed.pat {
            Pat::Ident(name) => name.ident.to_string(),
            _ => format!("parameter{}", arguments.len() + lists.len()),
        };
        names.span = syn::spanned::Spanned::span(&*typed.pat);
        if names_values(&called) {
            let first = names.lists.len();
            names.name_lists(&mut called)?;
            let mut plain = called.clone();
            rename(
                &mut plain,
                &names.lists[first..],
                &names.plain_lists[first..],
            );
            let name = format_ident!("list{}", lists.len(), span = Span::mixed_site());
            order.push((true, lists.len()));
            lists.push(Parameter {
                pattern: (*typed.pat).clone(),
                called,
                plain,
                name,
            });
        } else {
            names.name_elided(&mut called);
            let name = format_ident!("argument{}", arguments.len(), span = Span::mixed_site());
            order.push((false, arguments.len()));
            arguments.push(Parameter {
                pattern: (*typed.pat).clone(),
                plain: called.clone(),
                called,
                name,
            });
        }
    }

    let mut returns: Type = match &sig.output {
        ReturnType::Type(_, returns) => (**returns).clone(),
        ReturnType::Default => parse_quote!(()),
    };
    if names_values(&returns) {
        return Err(syn::Error::new_spanned(
            &returns,
            "a waiting function returns no list and no owned value: each is freed when the \
             call that made it ends. Take a list from the caller and push into it, or \
             return the items",
        ));
    }
    if let Some(target) = elision_target(&sig, &kept, &arguments, &lists) {
        Elided(target).visit_type_mut(&mut returns);
    }

    let argument_types: Vec<&Type> = arguments
        .iter()
        .map(|parameter| &parameter.called)
        .collect();
    let arguments_type = quote!((#(#argument_types,)*));
    let called_lists: Vec<&Type> = lists.iter().map(|parameter| &parameter.called).collect();
    let called_lists = quote!((#(#called_lists,)*));
    let plain_lists: Vec<&Type> = lists.iter().map(|parameter| &parameter.plain).collect();
    let plain_lists = quote!((#(#plain_lists,)*));
    let frame = Lifetime::new("'call", sig.ident.span());
    let bound_lists = &names.plain_lists;

    // The call's generics: 'run, the named lifetimes, those of the lists.
    let mut called_generics = generics.clone();
    for lifetime in names.arguments.iter().chain(&names.lists).rev() {
        called_generics.params.insert(0, parse_quote!(#lifetime));
    }
    called_generics.params.insert(0, parse_quote!(#run));
    let mut plain_generics = generics;
    for lifetime in names
        .arguments
        .iter()
        .chain(&names.plain_lists)
        .chain([&frame])
        .rev()
    {
        plain_generics.params.insert(0, parse_quote!(#lifetime));
    }
    plain_generics.params.insert(0, parse_quote!(#run));

    let plain_name = format_ident!("plain_{}", sig.ident);
    let entry = Ident::new("entry", Span::mixed_site());
    let arguments_name = Ident::new("arguments", Span::mixed_site());
    let mark = Ident::new("mark", Span::mixed_site());
    let run_name = Ident::new("run", Span::call_site());
    let list_patterns: Vec<&Pat> = lists.iter().map(|parameter| &parameter.pattern).collect();
    let argument_patterns: Vec<&Pat> = arguments
        .iter()
        .map(|parameter| &parameter.pattern)
        .collect();
    let body = crate::waits::body(&block.stmts, &returns)?;

    let lint_attributes: Vec<TokenStream> = attrs
        .iter()
        .filter(|attribute| {
            ["allow", "expect", "warn", "deny"]
                .iter()
                .any(|lint| attribute.path().is_ident(lint))
        })
        .map(|attribute| {
            // An expectation met in one of the two functions is unmet in
            // the other.
            let mut attribute = attribute.clone();
            if attribute.path().is_ident("expect")
                && let syn::Meta::List(list) = &mut attribute.meta
            {
                list.path = parse_quote!(allow);
            }
            quote!(#attribute)
        })
        .collect();
    let (plain_impl, _, plain_where) = plain_generics.split_for_impl();
    // What the types refuse of the lists is said at the first of them.
    let list_span = lists.first().map_or_else(Span::call_site, |list| {
        syn::spanned::Spanned::span(&list.pattern)
    });
    let entry_parameter = quote_spanned! {list_span=>
        #entry: ::luminus_rules::Entry<#run, #frame, #plain_lists>
    };
    let open_entry = quote_spanned! {list_span=>
        let (#run_name, (#(#list_patterns,)*)) = #entry.open();
    };
    let plain_function = quote! {
        #[doc(hidden)]
        #[inline]
        #[allow(clippy::too_many_arguments, clippy::needless_pass_by_value, clippy::type_complexity, elided_lifetimes_in_paths)]
        #(#lint_attributes)*
        fn #plain_name #plain_impl (
            #receiver,
            #entry_parameter,
            #arguments_name: #arguments_type,
            #mark: ::luminus_rules::Mark,
        ) -> ::luminus_rules::Start<#returns> #plain_where {
            #open_entry
            let (#(#argument_patterns,)*) = #arguments_name;
            let _ = #run_name;
            let _ = #mark;
            #body
        }
    };

    let path = if in_impl {
        quote!(Self::#plain_name)
    } else {
        quote!(#plain_name)
    };
    let argument_names = arguments.iter().map(|parameter| &parameter.name);
    let list_names = lists.iter().map(|parameter| &parameter.name);
    let mut inputs: Vec<TokenStream> = Vec::new();
    if let Some(FnArg::Receiver(receiver)) = sig.inputs.first() {
        inputs.push(quote!(#receiver));
    }
    for &(list, index) in &order {
        let parameter = if list {
            &lists[index]
        } else {
            &arguments[index]
        };
        let (name, ty) = (&parameter.name, &parameter.called);
        inputs.push(quote!(#name: #ty));
    }
    let (called_impl, _, called_where) = called_generics.split_for_impl();
    let ident = &sig.ident;
    let constness = &sig.constness;
    let safety = &sig.safety;
    let outer_attributes: Vec<TokenStream> = attrs
        .iter()
        .map(|attribute| {
            let mut attribute = attribute.clone();
            if attribute.path().is_ident("expect")
                && let syn::Meta::List(list) = &mut attribute.meta
            {
                list.path = parse_quote!(allow);
            }
            quote!(#attribute)
        })
        .collect();
    let nested = (!in_impl).then(|| plain_function.clone());
    let sibling = in_impl.then_some(plain_function);
    Ok(quote! {
        #(#outer_attributes)*
        #[deny(elided_lifetimes_in_paths)]
        // The type of the call is the macro's, never written by hand.
        #[allow(clippy::type_complexity)]
        #vis #constness #safety fn #ident #called_impl (#(#inputs),*)
            -> ::luminus_rules::Call<
                for<#frame, #(#bound_lists),*> fn(
                    #kept,
                    ::luminus_rules::Entry<#run, #frame, #plain_lists>,
                    #arguments_type,
                    ::luminus_rules::Mark,
                ) -> ::luminus_rules::Start<#returns>,
                #kept,
                #arguments_type,
                #called_lists,
            >
            #called_where
        {
            #nested
            ::luminus_rules::Call::new(
                #path,
                #receiver_value,
                (#(#argument_names,)*),
                (#(#list_names,)*),
            )
        }
        #sibling
    })
}

/// Whether `tokens` name `Self`.
fn names_self(tokens: TokenStream) -> bool {
    tokens.into_iter().any(|token| match token {
        TokenTree::Ident(ident) => ident == "Self",
        TokenTree::Group(group) => names_self(group.stream()),
        _ => false,
    })
}

/// Whether `name` is the type of what a call holds of its run: a list
/// (`Values`) or an owned value (`Owned`).
fn of_run(name: &Ident) -> bool {
    name == "Values" || name == "Owned"
}

/// Whether `ty` names `Values` or `Owned`.
fn names_values(ty: &Type) -> bool {
    fn within(tokens: TokenStream) -> bool {
        tokens.into_iter().any(|token| match token {
            TokenTree::Ident(ident) => of_run(&ident),
            TokenTree::Group(group) => within(group.stream()),
            _ => false,
        })
    }
    within(quote!(#ty))
}

/// The lifetimes the macro names.
struct Lifetimes {
    /// Elided in parameters that are not lists.
    arguments: Vec<Lifetime>,
    /// The parameter whose elided lifetimes are being named, and where it
    /// is written.
    parameter: String,
    span: Span,
    /// Of the lists, as the call writes them, and as the plain function.
    lists: Vec<Lifetime>,
    plain_lists: Vec<Lifetime>,
}

impl Lifetimes {
    fn new(span: Span) -> Self {
        Lifetimes {
            arguments: Vec::new(),
            parameter: String::new(),
            span,
            lists: Vec::new(),
            plain_lists: Vec::new(),
        }
    }

    /// A name for a lifetime elided in the parameter in work: `'lent_`
    /// and the parameter's name, which the errors of a frame that keeps
    /// it say.
    fn argument(&mut self) -> Lifetime {
        let taken = |name: &str, names: &Lifetimes| {
            names
                .arguments
                .iter()
                .any(|lifetime| lifetime.ident == name)
        };
        let mut name = format!("lent_{}", self.parameter);
        let mut count = 1;
        while taken(&name, self) {
            count += 1;
            name = format!("lent_{}{count}", self.parameter);
        }
        let named = Lifetime::new(&format!("'{name}"), self.span);
        self.arguments.push(named.clone());
        named
    }

    /// Each lifetime elided in `ty`, named.
    fn name_elided(&mut self, ty: &mut Type) {
        struct Elisions<'a>(&'a mut Lifetimes);
        impl VisitMut for Elisions<'_> {
            fn visit_type_reference_mut(&mut self, reference: &mut syn::TypeReference) {
                if reference.lifetime.is_none() {
                    reference.lifetime = Some(self.0.argument());
                }
                visit_mut::visit_type_reference_mut(self, reference);
            }
            fn visit_lifetime_mut(&mut self, lifetime: &mut Lifetime) {
                if lifetime.ident == "_" {
                    *lifetime = self.0.argument();
                }
            }
            // A lifetime elided in `Fn(&T)` or `fn(&T)` is the function's.
            fn visit_type_fn_ptr_mut(&mut self, _: &mut syn::TypeFnPtr) {}
            fn visit_parenthesized_generic_arguments_mut(
                &mut self,
                _: &mut syn::ParenthesizedGenericArguments,
            ) {
            }
        }
        Elisions(self).visit_type_mut(ty);
    }

    /// The lifetime of each `Values` in `ty` named as a list's, and each
    /// other elided lifetime as an argument's.
    fn name_lists(&mut self, ty: &mut Type) -> syn::Result<()> {
        struct Lists<'a> {
            names: &'a mut Lifetimes,
            error: Option<syn::Error>,
        }
        impl VisitMut for Lists<'_> {
            fn visit_type_path_mut(&mut self, path: &mut syn::TypePath) {
                if let Some(last) = path.path.segments.last_mut()
                    && of_run(&last.ident)
                    && let PathArguments::AngleBracketed(arguments) = &mut last.arguments
                {
                    let index = self.names.lists.len();
                    let parameter = &self.names.parameter;
                    let span = self.names.span;
                    let suffix = if self
                        .names
                        .lists
                        .iter()
                        .any(|list| list.ident == format!("caller_{parameter}"))
                    {
                        index.to_string()
                    } else {
                        String::new()
                    };
                    let named = Lifetime::new(&format!("'caller_{parameter}{suffix}"), span);
                    let plain = Lifetime::new(&format!("'given_{parameter}{suffix}"), span);
                    match arguments.args.first_mut() {
                        Some(GenericArgument::Lifetime(lifetime)) if lifetime.ident == "_" => {
                            *lifetime = named.clone();
                        }
                        Some(GenericArgument::Lifetime(lifetime)) => {
                            self.error.get_or_insert(syn::Error::new(
                                lifetime.span(),
                                "the lifetime of a list or an owned value is the macro's to name: \
                                 write `Values<T>` or `Owned<T>`",
                            ));
                            return;
                        }
                        _ => arguments
                            .args
                            .insert(0, GenericArgument::Lifetime(named.clone())),
                    }
                    self.names.lists.push(named);
                    self.names.plain_lists.push(plain);
                }
                visit_mut::visit_type_path_mut(self, path);
            }
            fn visit_type_reference_mut(&mut self, reference: &mut syn::TypeReference) {
                if reference.lifetime.is_none() {
                    reference.lifetime = Some(self.names.argument());
                }
                visit_mut::visit_type_reference_mut(self, reference);
            }
            fn visit_lifetime_mut(&mut self, lifetime: &mut Lifetime) {
                if lifetime.ident == "_" {
                    *lifetime = self.names.argument();
                }
            }
            fn visit_type_fn_ptr_mut(&mut self, _: &mut syn::TypeFnPtr) {}
            fn visit_parenthesized_generic_arguments_mut(
                &mut self,
                _: &mut syn::ParenthesizedGenericArguments,
            ) {
            }
        }
        let mut lists = Lists {
            names: self,
            error: None,
        };
        lists.visit_type_mut(ty);
        lists.error.map_or(Ok(()), Err)
    }
}

/// `ty` with each lifetime of `from` replaced by the one of `to` at its
/// place.
fn rename(ty: &mut Type, from: &[Lifetime], to: &[Lifetime]) {
    struct Rename<'a>(&'a [Lifetime], &'a [Lifetime]);
    impl VisitMut for Rename<'_> {
        fn visit_lifetime_mut(&mut self, lifetime: &mut Lifetime) {
            if let Some(at) = self.0.iter().position(|from| from == lifetime) {
                *lifetime = self.1[at].clone();
            }
        }
    }
    Rename(from, to).visit_type_mut(ty);
}

/// The lifetime an elided lifetime of the return type stands for: the
/// receiver's where it is a borrow, and otherwise the one lifetime of the
/// parameters, where there is one.
fn elision_target(
    sig: &syn::Signature,
    kept: &Type,
    arguments: &[Parameter],
    lists: &[Parameter],
) -> Option<Lifetime> {
    if matches!(sig.inputs.first(), Some(FnArg::Receiver(receiver)) if matches!(receiver.kind, syn::ReceiverKind::Reference(..)))
        && let Type::Reference(reference) = kept
    {
        return reference.lifetime.clone();
    }
    struct Found(Vec<Lifetime>);
    impl syn::visit::Visit<'_> for Found {
        fn visit_lifetime(&mut self, lifetime: &Lifetime) {
            self.0.push(lifetime.clone());
        }
        fn visit_type_fn_ptr(&mut self, _: &syn::TypeFnPtr) {}
        fn visit_parenthesized_generic_arguments(
            &mut self,
            _: &syn::ParenthesizedGenericArguments,
        ) {
        }
    }
    let mut found = Found(Vec::new());
    for parameter in arguments.iter().chain(lists) {
        syn::visit::Visit::visit_type(&mut found, &parameter.called);
    }
    match found.0.as_slice() {
        [only] => Some(only.clone()),
        _ => None,
    }
}

/// Each lifetime elided in a type, given the lifetime `.0`.
struct Elided(Lifetime);

impl VisitMut for Elided {
    fn visit_type_reference_mut(&mut self, reference: &mut syn::TypeReference) {
        if reference.lifetime.is_none() {
            reference.lifetime = Some(self.0.clone());
        }
        visit_mut::visit_type_reference_mut(self, reference);
    }
    fn visit_lifetime_mut(&mut self, lifetime: &mut Lifetime) {
        if lifetime.ident == "_" {
            *lifetime = self.0.clone();
        }
    }
    fn visit_type_fn_ptr_mut(&mut self, _: &mut syn::TypeFnPtr) {}
    fn visit_parenthesized_generic_arguments_mut(
        &mut self,
        _: &mut syn::ParenthesizedGenericArguments,
    ) {
    }
}

/// Each `impl Trait` of the parameters as a type parameter of its own.
fn types_of_impl_trait(sig: &mut syn::Signature) {
    struct Implicit(
        Vec<(
            Ident,
            syn::punctuated::Punctuated<TypeParamBound, syn::Token![+]>,
        )>,
    );
    impl VisitMut for Implicit {
        fn visit_type_mut(&mut self, ty: &mut Type) {
            if let Type::ImplTrait(implicit) = ty {
                let name = format_ident!("Implicit{}", self.0.len());
                self.0.push((name.clone(), implicit.bounds.clone()));
                *ty = parse_quote!(#name);
                return;
            }
            visit_mut::visit_type_mut(self, ty);
        }
    }
    let mut implicit = Implicit(Vec::new());
    for input in &mut sig.inputs {
        if let FnArg::Typed(typed) = input {
            implicit.visit_type_mut(&mut typed.ty);
        }
    }
    for (name, bounds) in implicit.0 {
        sig.generics.params.push(parse_quote!(#name: #bounds));
    }
}

/// Each lifetime and type parameter outlives `'run`, and each type
/// parameter holds no `Run` (`HoldsNoRun`): a frame may keep it across a
/// yield. The bounds are added where the writer bounds the parameter, in
/// its `where` clause or in its declaration, so that its bounds stay in
/// one place.
fn outlive_run(generics: &mut syn::Generics, run: &Lifetime) {
    let mut predicates = generics
        .where_clause
        .take()
        .map(|clause| clause.predicates)
        .unwrap_or_default();
    for parameter in &mut generics.params {
        match parameter {
            GenericParam::Lifetime(declared) => {
                let in_clause = predicates.iter_mut().find_map(|predicate| match predicate {
                    WherePredicate::Lifetime(bounded) if bounded.lifetime == declared.lifetime => {
                        Some(bounded)
                    }
                    _ => None,
                });
                match in_clause {
                    Some(bounded) => bounded.bounds.push(run.clone()),
                    None => declared.bounds.push(run.clone()),
                }
            }
            GenericParam::Type(declared) => {
                let name = &declared.ident;
                let in_clause = predicates.iter_mut().find_map(|predicate| match predicate {
                    WherePredicate::Type(bounded)
                        if matches!(&bounded.bounded_ty, Type::Path(path) if path.qself.is_none() && path.path.is_ident(name)) =>
                    {
                        Some(bounded)
                    }
                    _ => None,
                });
                let bounds: [TypeParamBound; 2] = [
                    TypeParamBound::Lifetime(run.clone()),
                    parse_quote!(::luminus_rules::HoldsNoRun),
                ];
                match in_clause {
                    Some(bounded) => bounded.bounds.extend(bounds),
                    None => declared.bounds.extend(bounds),
                }
            }
            GenericParam::Const(_) => {}
        }
    }
    if !predicates.is_empty() {
        generics.make_where_clause().predicates = predicates;
    }
}
