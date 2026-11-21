//! What the attributes ask of a body: where it awaits, and the
//! arguments of a macro read as expressions, so that an `.await` or a `?`
//! inside `assert!(..)` or `format!(..)` is rewritten as anywhere else.
//!
//! A closure, an `async` block and a nested item are their own code: an
//! `.await` in them is not the function's, and a `?` or a `return` in
//! them is theirs.

use proc_macro2::{Delimiter, Group, Span, TokenStream, TokenTree};
use quote::ToTokens;
use syn::punctuated::Punctuated;
use syn::visit::{self, Visit};
use syn::{Expr, ExprAsync, ExprAwait, ExprClosure, Item, Macro, Token};

/// Whether `tokens` hold `.await`.
pub(crate) fn tokens_await(tokens: TokenStream) -> bool {
    let mut dot = false;
    for token in tokens {
        match token {
            TokenTree::Group(group) => {
                if tokens_await(group.stream()) {
                    return true;
                }
                dot = false;
            }
            TokenTree::Ident(ident) if dot && ident == "await" => return true,
            TokenTree::Punct(punct) => dot = punct.as_char() == '.',
            _ => dot = false,
        }
    }
    false
}

/// The arguments of `mac`, each rewritten by `rewrite`, where they are
/// expressions separated by commas; a mistake at the macro where they
/// are not.
pub(crate) fn rewrite_arguments(
    mac: &mut Macro,
    why: &str,
    mut rewrite: impl FnMut(&mut Expr),
) -> syn::Result<()> {
    let mut arguments = mac
        .parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)
        .map_err(|_| {
            syn::Error::new_spanned(
                &*mac,
                format!("{why} inside a macro whose arguments are not expressions: write it outside the macro"),
            )
        })?;
    for argument in &mut arguments {
        rewrite(argument);
    }
    mac.tokens = arguments.into_token_stream();
    Ok(())
}

/// Each `.await` inside a closure of `node`: a closure is plain code and
/// cannot wait.
pub(crate) fn awaits_in_closures(block: &syn::Block) -> Vec<syn::Error> {
    struct InClosures {
        depth: usize,
        errors: Vec<syn::Error>,
    }
    impl<'ast> Visit<'ast> for InClosures {
        fn visit_expr_await(&mut self, node: &'ast ExprAwait) {
            if self.depth > 0 {
                self.errors.push(syn::Error::new(
                    node.await_token.span,
                    "a closure cannot wait: it runs as plain code. Write a loop, or a `#[waits]` function",
                ));
            }
            visit::visit_expr_await(self, node);
        }
        fn visit_expr_closure(&mut self, node: &'ast ExprClosure) {
            if node.asyncness.is_some() {
                return;
            }
            self.depth += 1;
            visit::visit_expr_closure(self, node);
            self.depth -= 1;
        }
        fn visit_expr_async(&mut self, _: &'ast ExprAsync) {}
        fn visit_item(&mut self, _: &'ast Item) {}
    }
    let mut visitor = InClosures {
        depth: 0,
        errors: Vec::new(),
    };
    visitor.visit_block(block);
    visitor.errors
}

/// `inner` as an expression in parentheses, so that it stands where any
/// operand stands (`x?`, `x.f()`). The parentheses are the macro's, so
/// no lint takes them for the writer's.
pub(crate) fn parenthesized(inner: TokenStream) -> Expr {
    let mut group = Group::new(Delimiter::Parenthesis, inner);
    group.set_span(Span::call_site());
    Expr::Verbatim(TokenTree::Group(group).into())
}
