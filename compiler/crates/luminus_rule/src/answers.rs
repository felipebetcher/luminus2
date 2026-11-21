//! `#[answers]`: the function that answers a question becomes the
//! coroutine the engine resumes.
//!
//! `fn name(PARAMETERS) -> RETURN { BODY }` becomes
//! `fn name(PARAMETERS) -> impl Coroutine<Reply, Yield = Verb, Return = RETURN> + Copy + Unpin`,
//! a coroutine whose body is BODY, and each `REQUEST.await` in BODY runs
//! the request (itself such a coroutine) until it answers: each verb it
//! yields is yielded on, and each reply handed back to it.
//!
//! A rule is handed what its language's rules share as a parameter
//! `world: &W`, `W` being `luminus_rules::Shareable`. A rule that declares
//! no such parameter gets one, of any world: `fn name<'world,
//! LanguageWorld>(PARAMETERS, world: &'world LanguageWorld)`, so it runs
//! in every language.
//!
//! A crate that writes rules turns on `coroutines` (a rule is one),
//! `coroutine_clone` (a trial copies it) and `coroutine_trait`.

use proc_macro2::{Span, TokenStream};
use quote::{quote, quote_spanned};
use syn::visit_mut::{self, VisitMut};
use syn::{
    Expr, ExprAsync, ExprClosure, FnArg, Ident, Item, ItemFn, Macro, Pat, ReturnType, parse_quote,
};

use crate::awaits::{awaits_in_closures, parenthesized, tokens_await};

pub(crate) fn answers(arguments: TokenStream, item: TokenStream) -> TokenStream {
    if !arguments.is_empty() {
        return syn::Error::new_spanned(arguments, "`#[answers]` takes no arguments")
            .to_compile_error();
    }
    let function: ItemFn = match syn::parse2(item) {
        Ok(function) => function,
        Err(error) => return error.to_compile_error(),
    };
    rule(function).unwrap_or_else(syn::Error::into_compile_error)
}

fn rule(mut function: ItemFn) -> syn::Result<TokenStream> {
    let mut errors = awaits_in_closures(&function.block).into_iter();
    if let Some(mut first) = errors.next() {
        first.extend(errors);
        return Err(first);
    }
    let returns = match &function.sig.output {
        ReturnType::Type(_, returns) => (**returns).clone(),
        ReturnType::Default => {
            return Err(syn::Error::new_spanned(
                &function.sig,
                "a rule says what it answers: `-> Result<_, Refusal>`",
            ));
        }
    };
    let has_world = function.sig.inputs.iter().any(|input| {
        matches!(input, FnArg::Typed(typed) if matches!(&*typed.pat, Pat::Ident(name) if name.ident == "world"))
    });
    if !has_world {
        // Lifetimes come first.
        function.sig.generics.params.insert(0, parse_quote!('world));
        function
            .sig
            .generics
            .params
            .push(parse_quote!(LanguageWorld: ::luminus_rules::Shareable + 'world));
        function
            .sig
            .inputs
            .push(parse_quote!(world: &'world LanguageWorld));
    }
    function.sig.output = parse_quote!(
        -> impl ::std::ops::Coroutine<::luminus_rules::Reply, Yield = ::luminus_rules::Verb, Return = #returns>
            + ::std::marker::Copy + ::std::marker::Unpin
    );
    let mut body = *function.block;
    let mut requests = Requests { errors: Vec::new() };
    requests.visit_block_mut(&mut body);
    let mut errors = requests.errors.into_iter();
    if let Some(mut first) = errors.next() {
        first.extend(errors);
        return Err(first);
    }
    let statements = body.stmts;
    let ItemFn {
        attrs, vis, sig, ..
    } = function;
    // The world is used once, so a rule that reads none of it is not
    // warned of a parameter it did not write.
    Ok(quote! {
        #(#attrs)*
        #vis #sig {
            #[coroutine]
            move |_: ::luminus_rules::Reply| -> #returns {
                let _ = world;
                #(#statements)*
            }
        }
    })
}

/// Each `REQUEST.await` as the loop that runs the request.
struct Requests {
    errors: Vec<syn::Error>,
}

impl VisitMut for Requests {
    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        visit_mut::visit_expr_mut(self, expr);
        let Expr::Await(awaited) = expr else {
            return;
        };
        let request = &awaited.base;
        let running = Ident::new("running", Span::mixed_site());
        let reply = Ident::new("reply", Span::mixed_site());
        let verb = Ident::new("verb", Span::mixed_site());
        let answer = Ident::new("answer", Span::mixed_site());
        // The state the request gave is gone before the yield, so that
        // what the request answers is kept across no yield.
        *expr = parenthesized(quote_spanned! {awaited.await_token.span=>
            {
                let mut #running = #request;
                let mut #reply = ::luminus_rules::Reply::Start;
                loop {
                    let #verb = match ::std::ops::Coroutine::resume(
                        ::std::pin::Pin::new(&mut #running),
                        #reply,
                    ) {
                        ::std::ops::CoroutineState::Yielded(#verb) => #verb,
                        ::std::ops::CoroutineState::Complete(#answer) => break #answer,
                    };
                    #reply = yield #verb;
                }
            }
        });
    }

    fn visit_expr_closure_mut(&mut self, _: &mut ExprClosure) {}
    fn visit_expr_async_mut(&mut self, _: &mut ExprAsync) {}
    fn visit_item_mut(&mut self, _: &mut Item) {}

    fn visit_macro_mut(&mut self, mac: &mut Macro) {
        if !tokens_await(mac.tokens.clone()) {
            return;
        }
        let mut inner = Requests { errors: Vec::new() };
        let rewritten = crate::awaits::rewrite_arguments(mac, "an `.await`", |argument| {
            inner.visit_expr_mut(argument);
        });
        self.errors.extend(inner.errors);
        if let Err(error) = rewritten {
            self.errors.push(error);
        }
    }
}
