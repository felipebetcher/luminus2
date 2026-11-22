//! The body of a waiting function (`call.rs` makes the call around it):
//! one coroutine, begun where the call is awaited.
//!
//! BODY becomes
//!
//! ```text
//! begin(run, mark, move || #[coroutine] move |mut run: Run<'run, '_>| -> R { BODY })
//! ```
//!
//! with each `EXPRESSION.await` in BODY written as a start of the
//! expression that goes on with its value where it ended, and yields
//! where it waits:
//!
//! ```text
//! 'awaited: {
//!     let waiting = match Waitable::start(EXPRESSION, run) {
//!         Start::Done(value) => break 'awaited value,
//!         Start::Waits(waiting) => waiting,
//!     };
//!     run = yield Pushed;
//!     taken(run, waiting)
//! }
//! ```
//!
//! The yield gives the `Run` of the thread that resumes the coroutine,
//! which may not be the thread it yielded on: so `run` is written anew,
//! the `run` from before is not live across the yield, and the frame
//! keeps none (`HoldsNoRun`, `luminus_rules::runs`).
//!
//! The statements are the writer's, in the writer's order, in one
//! coroutine: rustc checks every borrow of the body as it checks any
//! coroutine, and the macro decides nothing about them. The executor
//! runs the coroutine in place where it is begun and keeps its frame only
//! where it yields (`luminus_rules::runs`).
//!
//! A `for` loop whose body awaits keeps its iterator across the wait, so
//! it walks `loop_over(E)`, which is `Copy`, handing each step the run:
//!
//! ```text
//! let mut walk = loop_over(E);
//! 'label: while let Some(item) = Walk::next(&mut walk, run) {
//!     let PATTERN = item;
//!     BODY
//! }
//! ```
//! Closures, `async` blocks
//! and items are their own code: an `.await` in a closure is refused
//! (`awaits.rs`), and one in a macro's arguments is rewritten as anywhere
//! else.
//!
//! Time: O(the tokens of the function).

use proc_macro2::{Span, TokenStream};
use quote::{ToTokens, quote_spanned};
use syn::visit::{self, Visit};
use syn::visit_mut::{self, VisitMut};
use syn::{Expr, ExprAsync, ExprAwait, ExprClosure, Ident, Item, Macro, Stmt, Type};

use crate::awaits::{parenthesized, rewrite_arguments, tokens_await};

/// The body of a waiting function: the statements of its plain function,
/// after `run` and `mark` are bound. `returns` is what it gives.
pub(crate) fn body(statements: &[Stmt], returns: &Type) -> syn::Result<TokenStream> {
    let run = Ident::new("run", Span::call_site());
    let mark = Ident::new("mark", Span::mixed_site());
    let mut waits = Waits {
        run: run.clone(),
        awaits: false,
        errors: Vec::new(),
    };
    let mut written = TokenStream::new();
    for statement in statements {
        let mut statement = statement.clone();
        waits.visit_stmt_mut(&mut statement);
        statement.to_tokens(&mut written);
    }
    let mut errors = waits.errors.into_iter();
    if let Some(mut first) = errors.next() {
        first.extend(errors);
        return Err(first);
    }
    let at = statements
        .first()
        .map_or_else(Span::call_site, syn::spanned::Spanned::span);
    // `run` is written at each `.await`, so it is `mut` where there is one.
    let changes = waits.awaits.then(|| quote_spanned! {at=> mut });
    Ok(quote_spanned! {at=>
        ::luminus_rules::begin(#run, #mark, move || {
            #[coroutine]
            move |#changes #run: ::luminus_rules::Run<'run, '_>| -> #returns {
                #written
            }
        })
    })
}

/// Code of a coroutine: each `.await` starts its operand, waits for it
/// and takes `run` anew, and a loop whose body awaits walks a `Copy`
/// walk, handed the run at each step.
struct Waits {
    run: Ident,
    /// Whether an `.await` was written.
    awaits: bool,
    errors: Vec<syn::Error>,
}

impl VisitMut for Waits {
    fn visit_expr_mut(&mut self, expression: &mut Expr) {
        let loop_awaits = matches!(expression, Expr::ForLoop(looped) if holds_await(&looped.body));
        visit_mut::visit_expr_mut(self, expression);
        match expression {
            Expr::Await(awaited) => {
                self.awaits = true;
                let run = &self.run;
                let operand = &awaited.base;
                let value = Ident::new("value", Span::mixed_site());
                let waiting = Ident::new("waiting", Span::mixed_site());
                let awaited_label = syn::Lifetime {
                    apostrophe: Span::mixed_site(),
                    ident: Ident::new("awaited", Span::mixed_site()),
                };
                // The yield is written where the writer wrote `.await`, so
                // that what is kept across it is named there. The start's
                // value is gone before the yield, so a callee's result
                // that is not `Copy` is not kept across it.
                *expression = parenthesized(quote_spanned! {awaited.await_token.span=>
                    #awaited_label: {
                        let #waiting = match ::luminus_rules::Waitable::start(#operand, #run) {
                            ::luminus_rules::Start::Done(#value) => break #awaited_label #value,
                            ::luminus_rules::Start::Waits(#waiting) => #waiting,
                        };
                        #run = yield ::luminus_rules::Pushed;
                        ::luminus_rules::taken(#run, #waiting)
                    }
                });
            }
            Expr::ForLoop(looped) if loop_awaits => {
                let run = &self.run;
                let walk = Ident::new("walk", Span::mixed_site());
                let item = Ident::new("item", Span::mixed_site());
                let syn::ExprForLoop {
                    attrs,
                    label,
                    for_token,
                    pat,
                    expr,
                    body,
                    ..
                } = looped;
                *expression = Expr::Verbatim(quote_spanned! {for_token.span=>
                    #(#attrs)*
                    {
                        let mut #walk = ::luminus_rules::loop_over(#expr);
                        #label while let ::core::option::Option::Some(#item) =
                            ::luminus_rules::Walk::next(&mut #walk, #run)
                        {
                            let #pat = #item;
                            #body
                        }
                    }
                });
            }
            _ => {}
        }
    }

    fn visit_expr_closure_mut(&mut self, _: &mut ExprClosure) {}
    fn visit_expr_async_mut(&mut self, _: &mut ExprAsync) {}
    fn visit_item_mut(&mut self, _: &mut Item) {}

    fn visit_macro_mut(&mut self, mac: &mut Macro) {
        if !tokens_await(mac.tokens.clone()) {
            return;
        }
        let mut inner = Waits {
            run: self.run.clone(),
            awaits: false,
            errors: Vec::new(),
        };
        let rewritten = rewrite_arguments(mac, "an `.await`", |argument| {
            inner.visit_expr_mut(argument);
        });
        self.awaits |= inner.awaits;
        self.errors.extend(inner.errors);
        if let Err(error) = rewritten {
            self.errors.push(error);
        }
    }
}

/// Whether the body of a loop awaits, outside closures, `async` blocks
/// and items.
fn holds_await(block: &syn::Block) -> bool {
    struct Finder {
        found: bool,
    }
    impl<'ast> Visit<'ast> for Finder {
        fn visit_expr_await(&mut self, _: &'ast ExprAwait) {
            self.found = true;
        }
        fn visit_expr_closure(&mut self, _: &'ast ExprClosure) {}
        fn visit_expr_async(&mut self, _: &'ast ExprAsync) {}
        fn visit_item(&mut self, _: &'ast Item) {}
        fn visit_macro(&mut self, mac: &'ast Macro) {
            if tokens_await(mac.tokens.clone()) {
                self.found = true;
            }
        }
    }
    let mut finder = Finder { found: false };
    visit::visit_block(&mut finder, block);
    finder.found
}
