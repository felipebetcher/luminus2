//! `#[waits]`: a function that may wait becomes a call that runs where it
//! is awaited, on the frame stack of its run (`luminus_rules::runs`).
//!
//! `fn f(PARAMETERS) -> R { BODY }` becomes
//!
//! ```text
//! fn f<'run>(PARAMETERS) -> Call<impl FnOnce(Run<'run>, Mark) -> Start<R>> {
//!     Call::new(move |run, mark| { START FORM OF BODY })
//! }
//! ```
//!
//! A call is a value: `f(arguments)` keeps the arguments and runs
//! nothing. `EXPRESSION.await` runs it: in a coroutine, it starts the
//! call, goes on with its value where it ended, and yields until it ends
//! where it waits. `run` is the run's token; the writer may name it.
//! Each named lifetime and type parameter of `f` outlives `'run`: a frame
//! may keep it. A parameter with an elided lifetime may borrow a local of
//! the caller, and is read only where no frame keeps it.
//!
//! The start form is BODY as plain code up to the first statement that
//! awaits; from there the rest is a coroutine (`begin`). That statement
//! is taken apart where its shape allows:
//!
//! - **Forward.** `E.await` as the value of the function, or `return
//!   E.await`, hands back the start of `E` itself, with no frame.
//! - **The first await of a statement.** Where an `E.await` is what the
//!   statement evaluates first (`let x = E.await?;`, `Ok(E.await?)`,
//!   `match E.await {..}`), `E` is started in plain code. Where the
//!   statement and the rest of its block await nothing more, the rest
//!   stays plain where `E` ended, and only where it waits is the rest a
//!   coroutine. Otherwise the rest is a coroutine that begins with the
//!   value of `E`, or waits for it.
//! - **Branches.** Where the statement is an `if`, a `match` or a block
//!   whose condition awaits nothing, each branch that awaits is formed
//!   as a body of its own, its value bound as the statement binds it and
//!   every statement after the branching one copied into its coroutine;
//!   each branch that awaits nothing stays plain, and so does the rest
//!   after them. A branch whose bindings the rest names would shadow
//!   them, so the statement is not taken apart.
//! - **Otherwise** the rest from that statement is one coroutine. That is
//!   always right, and costs a frame: the start form never refuses a
//!   shape.
//!
//! In the plain part, `?` and `return` hand back `Start::Done`; in a
//! coroutine they end it. A `for` loop whose body awaits keeps its
//! iterator across the wait, so it goes over `loop_over(E)`, which is
//! `Copy`. Closures, `async` blocks and items are their own code. Items
//! of a block stay in its plain part, where the coroutines made in the
//! block see them.
//!
//! `#[waits(whole)]` makes the body one coroutine: the start form with
//! no plain part, which the tests compare the start form with.
//!
//! Time: O(the tokens of the function) for each copy of a rest: a rest
//! is copied once for each branch that awaits around it.

use std::collections::BTreeSet;

use proc_macro2::{Span, TokenStream, TokenTree};
use quote::{ToTokens, quote, quote_spanned};
use syn::visit::{self, Visit};
use syn::visit_mut::{self, VisitMut};
use syn::{
    Arm, BinOp, Block, Expr, ExprAsync, ExprAwait, ExprClosure, ExprIf, GenericParam, Ident, Item,
    ItemFn, Lifetime, Local, Macro, Pat, PatIdent, ReturnType, Stmt, Type, WherePredicate,
    parse_quote,
};

use crate::awaits::{awaits_in_closures, parenthesized, rewrite_arguments, tokens_await};

pub(crate) fn waits(arguments: TokenStream, item: TokenStream) -> TokenStream {
    let whole = match arguments.to_string().as_str() {
        "" => false,
        "whole" => true,
        _ => {
            return syn::Error::new_spanned(arguments, "`#[waits]` takes no argument, or `whole`")
                .to_compile_error();
        }
    };
    let function: ItemFn = match syn::parse2(item) {
        Ok(function) => function,
        Err(error) => return error.to_compile_error(),
    };
    expand(function, whole).unwrap_or_else(syn::Error::into_compile_error)
}

fn expand(mut function: ItemFn, whole: bool) -> syn::Result<TokenStream> {
    if let Some(asyncness) = function.sig.asyncness {
        return Err(syn::Error::new_spanned(
            asyncness,
            "a waiting function is not `async`: `#[waits]` makes it one that may wait",
        ));
    }
    let mut errors = awaits_in_closures(&function.block).into_iter();
    if let Some(mut first) = errors.next() {
        first.extend(errors);
        return Err(first);
    }
    let returns: Type = match &function.sig.output {
        ReturnType::Type(_, returns) => (**returns).clone(),
        ReturnType::Default => parse_quote!(()),
    };
    let run_lifetime = Lifetime::new("'run", Span::call_site());
    outlive_run(&mut function.sig.generics, &run_lifetime);
    function.sig.output = parse_quote!(
        -> ::luminus_rules::Call<
            impl ::core::ops::FnOnce(::luminus_rules::Run<#run_lifetime>, ::luminus_rules::Mark)
                -> ::luminus_rules::Start<#returns>
        >
    );
    let mut form = Form {
        names: Names::new(),
        returns,
        errors: Vec::new(),
    };
    let statements = &function.block.stmts;
    let body = if whole {
        let (items, statements) = items_apart(statements);
        let begun = form.coroutine_of(
            &statements,
            &Continuation::Return,
            first_await_at(&statements),
        );
        quote!(#(#items)* #begun)
    } else {
        form.block(statements, Position::Tail, &Continuation::Return)
    };
    let mut errors = form.errors.into_iter();
    if let Some(mut first) = errors.next() {
        first.extend(errors);
        return Err(first);
    }
    let Names { run, mark, .. } = &form.names;
    let returns = &form.returns;
    let ItemFn {
        attrs, vis, sig, ..
    } = &function;
    Ok(quote! {
        #(#attrs)*
        #vis #sig {
            ::luminus_rules::Call::new(
                move |#run: ::luminus_rules::Run<#run_lifetime>, #mark: ::luminus_rules::Mark|
                    -> ::luminus_rules::Start<#returns> {
                    let _ = #run;
                    let _ = #mark;
                    #body
                },
            )
        }
    })
}

/// Each lifetime and type parameter outlives `'run`: the bound is added
/// where the writer bounds the parameter, in its `where` clause or in its
/// declaration, so that its bounds stay in one place.
fn outlive_run(generics: &mut syn::Generics, run_lifetime: &Lifetime) {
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
                    Some(bounded) => bounded.bounds.push(run_lifetime.clone()),
                    None => declared.bounds.push(run_lifetime.clone()),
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
                let bound = syn::TypeParamBound::Lifetime(run_lifetime.clone());
                match in_clause {
                    Some(bounded) => bounded.bounds.push(bound),
                    None => declared.bounds.push(bound),
                }
            }
            GenericParam::Const(_) => {}
        }
    }
    generics.params.insert(0, parse_quote!(#run_lifetime));
    if !predicates.is_empty() {
        generics.make_where_clause().predicates = predicates;
    }
}

/// The names the expansion binds. `run` is the writer's to name; the
/// others are the macro's own.
struct Names {
    run: Ident,
    mark: Ident,
    started: Ident,
    value: Ident,
    waiting: Ident,
    residual: Ident,
}

impl Names {
    fn new() -> Self {
        let own = |name: &str| Ident::new(name, Span::mixed_site());
        Names {
            run: Ident::new("run", Span::call_site()),
            mark: own("mark"),
            started: own("started"),
            value: own("value"),
            waiting: own("waiting"),
            residual: own("residual"),
        }
    }
}

/// Whether the value of a block is the function's (`Tail`: the block
/// gives a `Start`), or the block's own (`Value`: it is a branch whose
/// value a statement binds, or a block without a value).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Position {
    Tail,
    Value,
}

/// What follows the value of a block, to the end of the function: in a
/// coroutine made inside a branch, the rest after the branching statement
/// is written there.
enum Continuation<'a> {
    /// The value is the function's.
    Return,
    /// A statement binds the value, then `rest` runs, and its block's
    /// value goes on to `outer`.
    Bind {
        binding: Binding<'a>,
        rest: &'a [Stmt],
        outer: &'a Continuation<'a>,
    },
}

enum Binding<'a> {
    /// `let PATTERN = BRANCH;`
    Let(&'a Local),
    /// `BRANCH;`
    Discard,
}

impl Continuation<'_> {
    /// The names the rests read: a branch that binds one of them cannot
    /// hold them, which it would shadow.
    fn names(&self, names: &mut BTreeSet<String>) {
        if let Continuation::Bind { rest, outer, .. } = self {
            for statement in *rest {
                idents(statement.to_token_stream(), names);
            }
            outer.names(names);
        }
    }
}

struct Form {
    names: Names,
    returns: Type,
    errors: Vec<syn::Error>,
}

impl Form {
    /// A block in start form: the statements of its braces.
    fn block(&mut self, statements: &[Stmt], position: Position, k: &Continuation) -> TokenStream {
        let (items, statements) = items_apart(statements);
        let has_value = matches!(statements.last(), Some(Stmt::Expr(_, None)));
        if position == Position::Tail && !has_value {
            // The function gives what the block gives, `()` or nothing.
            let inner = self.statements(&statements, Position::Value, k);
            let value = &self.names.value;
            return quote! {
                #(#items)*
                let #value = { #inner };
                #[allow(unreachable_code)]
                return ::luminus_rules::Start::Done(#value);
            };
        }
        let inner = self.statements(&statements, position, k);
        quote!(#(#items)* #inner)
    }

    fn statements(
        &mut self,
        statements: &[Stmt],
        position: Position,
        k: &Continuation,
    ) -> TokenStream {
        let mut out = TokenStream::new();
        for at in 0..statements.len() {
            let statement = &statements[at];
            let rest = &statements[at + 1..];
            let is_value = rest.is_empty() && matches!(statement, Stmt::Expr(_, None));
            // A `let` that binds no value yet is given one later: a
            // coroutine would take it unset.
            let unset = matches!(statement, Stmt::Local(local) if local.init.is_none())
                && holds_await(rest);
            if !unset && !holds_await(statement) {
                match statement {
                    Stmt::Expr(value, None) if is_value => {
                        out.extend(self.plain_value(value, position))
                    }
                    _ => out.extend(self.plain(statement)),
                }
                continue;
            }
            if !unset {
                if let Some(split) = self.first_await(&statements[at..], position, k) {
                    out.extend(split);
                    return out;
                }
                if let Some(branched) = self.branches(statement, rest, is_value, position, k) {
                    out.extend(branched);
                    continue;
                }
            }
            let begun = self.coroutine_of(&statements[at..], k, first_await_at(&statements[at..]));
            out.extend(exit(begun, position));
            return out;
        }
        out
    }

    /// A statement whose first evaluation is an `.await`: started in plain
    /// code, and the rest after it.
    fn first_await(
        &mut self,
        statements: &[Stmt],
        position: Position,
        k: &Continuation,
    ) -> Option<TokenStream> {
        let statement = &statements[0];
        let rest = &statements[1..];
        let is_value = rest.is_empty() && matches!(statement, Stmt::Expr(_, None));
        // A forward: the start of the callee is the function's.
        let forwarded = match statement {
            Stmt::Expr(Expr::Await(awaited), None)
                if is_value && position == Position::Tail && !holds_await(&*awaited.base) =>
            {
                Some((&awaited.base, false))
            }
            Stmt::Expr(Expr::Return(returned), _) => match returned.expr.as_deref() {
                Some(Expr::Await(awaited)) if !holds_await(&*awaited.base) => {
                    Some((&awaited.base, true))
                }
                _ => None,
            },
            _ => None,
        };
        let Names {
            run,
            mark,
            started,
            value,
            waiting,
            ..
        } = &self.names;
        let (run, mark, started, value, waiting) = (
            run.clone(),
            mark.clone(),
            started.clone(),
            value.clone(),
            waiting.clone(),
        );
        if let Some((base, returns)) = forwarded {
            let base = self.plain_expression((**base).clone());
            let start = quote!(::luminus_rules::Waitable::start_at(#base, #run, #mark));
            return Some(if returns {
                quote!(return #start;)
            } else {
                start
            });
        }
        let mut in_plain = statement.clone();
        let (base, span) = take_first_await(&mut in_plain, Expr::Verbatim(quote!(#value)))?;
        let base = self.plain_expression(base);
        let start = quote_spanned! {span=>
            let #started = ::luminus_rules::Waitable::start(#base, #run);
        };
        let mut in_coroutine = statement.clone();
        let read = quote_spanned! {span=>
            {
                if !::luminus_rules::ready(#run, #waiting) {
                    yield ::luminus_rules::Pushed;
                }
                ::luminus_rules::taken(#run, #waiting)
            }
        };
        take_first_await(&mut in_coroutine, parenthesized(read));
        let mut coroutine_statements = vec![in_coroutine];
        coroutine_statements.extend(rest.iter().cloned());
        let begun = self.coroutine_of(&coroutine_statements, k, span);
        if !holds_await(&in_plain) && !holds_await(rest) {
            // Where the callee ended, the rest goes on in plain code.
            let mut plain = vec![in_plain];
            plain.extend(rest.iter().cloned());
            let after = self.statements(&plain, position, k);
            return Some(quote_spanned! {span=>
                #start
                let #value = match #started {
                    ::luminus_rules::Start::Done(#value) => #value,
                    ::luminus_rules::Start::Waits(#waiting) => return #begun,
                };
                #after
            });
        }
        Some(
            quote_spanned! {span=>
                #start
                let #waiting = ::luminus_rules::waiting(#run, #started);
            }
            .into_iter()
            .chain(exit(begun, position))
            .collect(),
        )
    }

    /// A statement that branches on a condition that awaits nothing: each
    /// branch formed on its own.
    fn branches(
        &mut self,
        statement: &Stmt,
        rest: &[Stmt],
        is_value: bool,
        position: Position,
        k: &Continuation,
    ) -> Option<TokenStream> {
        let (branching, binding) = match statement {
            Stmt::Local(local) => match &local.init {
                Some(init) if init.diverge.is_none() => (&*init.expr, Binding::Let(local)),
                _ => return None,
            },
            Stmt::Expr(expr, _) => (expr, Binding::Discard),
            Stmt::Item(_) | Stmt::Macro(_) => return None,
        };
        let inner_k;
        let (arm_position, arm_k) = if is_value {
            (position, k)
        } else {
            inner_k = Continuation::Bind {
                binding,
                rest,
                outer: k,
            };
            (Position::Value, &inner_k)
        };
        let mut read_after = BTreeSet::new();
        arm_k.names(&mut read_after);
        let shadows = |bound: BTreeSet<String>| bound.iter().any(|name| read_after.contains(name));
        let branched: Expr = match branching {
            Expr::If(branch) => {
                if !self.if_can_branch(branch, &shadows) {
                    return None;
                }
                Expr::If(self.if_branches(branch, arm_position, arm_k))
            }
            Expr::Match(branch) => {
                if holds_await(&*branch.expr)
                    || branch.arms.iter().any(|arm| {
                        guard_of(&arm.pat).is_some_and(holds_await)
                            || (holds_await(&*arm.body) && shadows(bound_in_arm(arm)))
                    })
                {
                    return None;
                }
                let mut branch = branch.clone();
                self.plain_in(&mut branch.expr);
                for arm in &mut branch.arms {
                    if let Pat::Guard(guarded) = &mut arm.pat {
                        self.plain_in(&mut guarded.guard);
                    }
                    let body = statements_of(&arm.body);
                    *arm.body = Expr::Verbatim(self.branch(&body, arm_position, arm_k));
                    arm.comma = Some(Default::default());
                }
                Expr::Match(branch)
            }
            Expr::Block(block) if block.label.is_none() => {
                let mut bound = BTreeSet::new();
                bound_names(&block.block, &mut bound);
                if shadows(bound) {
                    return None;
                }
                let mut block = block.clone();
                let body = self.branch(&block.block.stmts, arm_position, arm_k);
                block.block.stmts = vec![Stmt::Expr(Expr::Verbatim(body), None)];
                Expr::Block(block)
            }
            _ => return None,
        };
        Some(match statement {
            Stmt::Local(local) => {
                let attributes = &local.attrs;
                let pattern = &local.pat;
                quote!(#(#attributes)* let #pattern = #branched;)
            }
            _ if is_value => branched.into_token_stream(),
            _ => quote!(#branched;),
        })
    }

    fn if_can_branch(&self, branch: &ExprIf, shadows: &impl Fn(BTreeSet<String>) -> bool) -> bool {
        if holds_await(&*branch.cond) {
            return false;
        }
        let mut bound = BTreeSet::new();
        bound_names_in(&branch.cond, &mut bound);
        bound_names(&branch.then_branch, &mut bound);
        if holds_await(&branch.then_branch) && shadows(bound) {
            return false;
        }
        match branch.else_branch.as_ref().map(|(_, other)| &**other) {
            None => true,
            Some(Expr::If(other)) => self.if_can_branch(other, shadows),
            Some(other) => {
                let mut bound = BTreeSet::new();
                bound_names_in(other, &mut bound);
                !(holds_await(other) && shadows(bound))
            }
        }
    }

    fn if_branches(&mut self, branch: &ExprIf, position: Position, k: &Continuation) -> ExprIf {
        let mut branch = branch.clone();
        self.plain_in(&mut branch.cond);
        let then = self.branch(&branch.then_branch.stmts, position, k);
        branch.then_branch.stmts = vec![Stmt::Expr(Expr::Verbatim(then), None)];
        let other = match branch.else_branch.take() {
            Some((_, other)) => match *other {
                Expr::If(other) => Expr::If(self.if_branches(&other, position, k)),
                other => {
                    let body = self.branch(&statements_of(&other), position, k);
                    Expr::Verbatim(body)
                }
            },
            // An `if` with no `else` gives `()` where it does not run.
            None => Expr::Verbatim(self.branch(&[], position, k)),
        };
        branch.else_branch = Some((Default::default(), Box::new(other)));
        branch
    }

    /// A branch as a block: in start form where it awaits, plain where
    /// it does not.
    fn branch(&mut self, statements: &[Stmt], position: Position, k: &Continuation) -> TokenStream {
        let body = self.block(statements, position, k);
        quote!({ #body })
    }

    /// The rest from `statements` on as one coroutine, followed by what
    /// `k` says follows, begun in the frame of the call.
    ///
    /// The frame is made by the first `.await` of the rest, at `at`: what
    /// the types refuse of the frame is said there.
    fn coroutine_of(&mut self, statements: &[Stmt], k: &Continuation, at: Span) -> TokenStream {
        let inner = self.in_coroutine(statements);
        let body = self.materialize(k, quote!({ #inner }));
        let Names { run, mark, .. } = &self.names;
        let returns = &self.returns;
        quote_spanned! {at=>
            ::luminus_rules::begin(#run, #mark, move || {
                #[coroutine]
                move |#run: ::luminus_rules::Run<'run>| -> #returns {
                    #body
                }
            })
        }
    }

    /// `inner`, a block, followed by every rest of `k`.
    fn materialize(&mut self, k: &Continuation, inner: TokenStream) -> TokenStream {
        match k {
            Continuation::Return => inner,
            Continuation::Bind {
                binding,
                rest,
                outer,
            } => {
                let (_, rest) = items_apart(rest);
                let rest = self.in_coroutine(&rest);
                let bound = match binding {
                    Binding::Let(local) => {
                        let attributes = &local.attrs;
                        let pattern = &local.pat;
                        quote!(#(#attributes)* let #pattern = #inner;)
                    }
                    Binding::Discard => quote!(#inner;),
                };
                self.materialize(outer, quote!({ #bound #rest }))
            }
        }
    }

    /// Statements as a coroutine runs them: each `.await` waits.
    fn in_coroutine(&mut self, statements: &[Stmt]) -> TokenStream {
        let mut out = TokenStream::new();
        for statement in statements {
            if matches!(statement, Stmt::Item(_)) {
                continue;
            }
            let mut statement = statement.clone();
            let mut waits = Waits {
                run: self.names.run.clone(),
                errors: Vec::new(),
            };
            waits.visit_stmt_mut(&mut statement);
            self.errors.extend(waits.errors);
            statement.to_tokens(&mut out);
        }
        out
    }

    fn plain(&mut self, statement: &Stmt) -> TokenStream {
        let mut statement = statement.clone();
        let mut plain = Plain {
            residual: self.names.residual.clone(),
            errors: Vec::new(),
        };
        plain.visit_stmt_mut(&mut statement);
        self.errors.extend(plain.errors);
        statement.into_token_stream()
    }

    fn plain_in(&mut self, expression: &mut Expr) {
        let mut plain = Plain {
            residual: self.names.residual.clone(),
            errors: Vec::new(),
        };
        plain.visit_expr_mut(expression);
        self.errors.extend(plain.errors);
    }

    fn plain_expression(&mut self, mut expression: Expr) -> TokenStream {
        self.plain_in(&mut expression);
        expression.into_token_stream()
    }

    /// The value of a block, in plain code: the function's, as `Done`.
    fn plain_value(&mut self, value: &Expr, position: Position) -> TokenStream {
        let value = self.plain_expression(value.clone());
        match position {
            Position::Tail => quote!(::luminus_rules::Start::Done(#value)),
            Position::Value => value,
        }
    }
}

/// How a plain part ends where its rest is `begun`: as the value of the
/// function, or by returning it.
fn exit(begun: TokenStream, position: Position) -> TokenStream {
    match position {
        Position::Tail => begun,
        Position::Value => quote!(return #begun;),
    }
}

/// The items of a block, and its other statements.
fn items_apart(statements: &[Stmt]) -> (Vec<&Stmt>, Vec<Stmt>) {
    let items = statements
        .iter()
        .filter(|statement| matches!(statement, Stmt::Item(_)))
        .collect();
    let others = statements
        .iter()
        .filter(|statement| !matches!(statement, Stmt::Item(_)))
        .cloned()
        .collect();
    (items, others)
}

/// The guard of the pattern of an arm.
fn guard_of(pattern: &Pat) -> Option<&Expr> {
    match pattern {
        Pat::Guard(guarded) => Some(&guarded.guard),
        _ => None,
    }
}

/// The statements of a branch: its block's, or its expression as the
/// value of one.
fn statements_of(branch: &Expr) -> Vec<Stmt> {
    match branch {
        Expr::Block(block) if block.label.is_none() && block.attrs.is_empty() => {
            block.block.stmts.clone()
        }
        other => vec![Stmt::Expr(other.clone(), None)],
    }
}

/// The `.await` that `statement` evaluates first, replaced by `hole`: its
/// operand, and where it was written.
fn take_first_await(statement: &mut Stmt, hole: Expr) -> Option<(Expr, Span)> {
    let expression = match statement {
        Stmt::Local(local) => &mut *local.init.as_mut()?.expr,
        Stmt::Expr(expression, _) => expression,
        Stmt::Item(_) | Stmt::Macro(_) => return None,
    };
    let found = first_await(expression)?;
    let Expr::Await(awaited) = std::mem::replace(found, hole) else {
        unreachable!("the first await is an await")
    };
    Some((*awaited.base, awaited.await_token.span))
}

/// The `.await` evaluated first in `expression`, where its operand awaits
/// nothing: what is evaluated before it reads a name or a literal that
/// the operand that awaits does not name, so it reads the same after the
/// call is started.
fn first_await(expression: &mut Expr) -> Option<&mut Expr> {
    if let Expr::Await(awaited) = expression
        && !holds_await(&*awaited.base)
    {
        return Some(expression);
    }
    let operands: Vec<&mut Expr> = match expression {
        Expr::Await(awaited) => vec![&mut *awaited.base],
        Expr::Try(tried) => vec![&mut *tried.expr],
        Expr::Field(field) => vec![&mut *field.base],
        Expr::MethodCall(call) => std::iter::once(&mut *call.receiver)
            .chain(call.args.iter_mut())
            .collect(),
        Expr::Call(call) if matches!(&*call.func, Expr::Path(_)) => call.args.iter_mut().collect(),
        Expr::Paren(inner) => vec![&mut *inner.expr],
        Expr::Unary(unary) => vec![&mut *unary.expr],
        // The right of `&&` and `||` runs only where the left says so.
        Expr::Binary(binary) if matches!(binary.op, BinOp::And(_) | BinOp::Or(_)) => {
            vec![&mut *binary.left]
        }
        Expr::Binary(binary) => vec![&mut *binary.left, &mut *binary.right],
        // The value assigned is evaluated before the place.
        Expr::Assign(assign) => vec![&mut *assign.right],
        Expr::Cast(cast) => vec![&mut *cast.expr],
        Expr::Reference(reference) => vec![&mut *reference.expr],
        Expr::Index(index) => vec![&mut *index.expr, &mut *index.index],
        Expr::Match(branch) => vec![&mut *branch.expr],
        Expr::If(branch) => vec![&mut *branch.cond],
        Expr::Let(binding) => vec![&mut *binding.expr],
        Expr::Return(returned) => returned.expr.iter_mut().map(|value| &mut **value).collect(),
        Expr::Tuple(tuple) => tuple.elems.iter_mut().collect(),
        Expr::Array(array) => array.elems.iter_mut().collect(),
        Expr::Struct(made) if made.rest.is_none() => made
            .fields
            .iter_mut()
            .map(|field| &mut field.expr)
            .collect(),
        _ => return None,
    };
    let mut before = BTreeSet::new();
    for operand in operands {
        if holds_await(&*operand) {
            let mut named = BTreeSet::new();
            idents(operand.to_token_stream(), &mut named);
            if before.iter().any(|name| named.contains(name)) {
                return None;
            }
            return first_await(operand);
        }
        if !reads_only(operand) {
            return None;
        }
        idents(operand.to_token_stream(), &mut before);
    }
    None
}

/// Whether evaluating `expression` only reads: a name, a literal, a
/// field of one, or a shared borrow of one.
fn reads_only(expression: &Expr) -> bool {
    match expression {
        Expr::Lit(_) | Expr::Path(_) => true,
        Expr::Field(field) => reads_only(&field.base),
        Expr::Paren(inner) => reads_only(&inner.expr),
        Expr::Reference(reference) => reference.mutability.is_none() && reads_only(&reference.expr),
        _ => false,
    }
}

/// Where the first `.await` of `statements` is written.
fn first_await_at(statements: &[Stmt]) -> Span {
    struct First(Option<Span>);
    impl<'ast> Visit<'ast> for First {
        fn visit_expr_await(&mut self, awaited: &'ast syn::ExprAwait) {
            visit::visit_expr_await(self, awaited);
            self.0.get_or_insert(awaited.await_token.span);
        }
        fn visit_expr_closure(&mut self, _: &'ast ExprClosure) {}
        fn visit_expr_async(&mut self, _: &'ast ExprAsync) {}
        fn visit_item(&mut self, _: &'ast Item) {}
        fn visit_macro(&mut self, mac: &'ast Macro) {
            if self.0.is_none() {
                self.0 = await_in(mac.tokens.clone());
            }
        }
    }
    fn await_in(tokens: TokenStream) -> Option<Span> {
        tokens.into_iter().find_map(|token| match token {
            TokenTree::Ident(ident) if ident == "await" => Some(ident.span()),
            TokenTree::Group(group) => await_in(group.stream()),
            _ => None,
        })
    }
    let mut first = First(None);
    for statement in statements {
        first.visit_stmt(statement);
        if first.0.is_some() {
            break;
        }
    }
    first.0.unwrap_or_else(Span::call_site)
}

/// The names `block` binds, outside closures and items.
fn bound_names(block: &Block, names: &mut BTreeSet<String>) {
    let mut finder = Bound { names };
    finder.visit_block(block);
}

fn bound_names_in(expression: &Expr, names: &mut BTreeSet<String>) {
    let mut finder = Bound { names };
    finder.visit_expr(expression);
}

fn bound_in_arm(arm: &Arm) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    let mut finder = Bound { names: &mut names };
    finder.visit_pat(&arm.pat);
    finder.visit_expr(&arm.body);
    names
}

struct Bound<'a> {
    names: &'a mut BTreeSet<String>,
}

impl<'ast> Visit<'ast> for Bound<'_> {
    fn visit_pat_ident(&mut self, pattern: &'ast PatIdent) {
        self.names.insert(pattern.ident.to_string());
        visit::visit_pat_ident(self, pattern);
    }
    fn visit_expr_closure(&mut self, _: &'ast ExprClosure) {}
    fn visit_item(&mut self, _: &'ast Item) {}
    fn visit_macro(&mut self, mac: &'ast Macro) {
        // A macro may bind any name it is handed.
        idents(mac.tokens.clone(), self.names);
    }
}

/// Every identifier in `tokens`.
fn idents(tokens: TokenStream, names: &mut BTreeSet<String>) {
    for token in tokens {
        match token {
            TokenTree::Ident(ident) => {
                names.insert(ident.to_string());
            }
            TokenTree::Group(group) => idents(group.stream(), names),
            TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
    }
}

/// Whether `node` awaits, outside closures, `async` blocks and items.
fn holds_await<N: ?Sized + Visited>(node: &N) -> bool {
    let mut finder = Finder { found: false };
    node.visited_by(&mut finder);
    finder.found
}

/// A node `Finder` can walk.
trait Visited {
    fn visited_by(&self, finder: &mut Finder);
}

impl Visited for Expr {
    fn visited_by(&self, finder: &mut Finder) {
        finder.visit_expr(self);
    }
}

impl Visited for syn::Stmt {
    fn visited_by(&self, finder: &mut Finder) {
        finder.visit_stmt(self);
    }
}

impl Visited for [syn::Stmt] {
    fn visited_by(&self, finder: &mut Finder) {
        for statement in self {
            finder.visit_stmt(statement);
        }
    }
}

impl Visited for syn::Block {
    fn visited_by(&self, finder: &mut Finder) {
        finder.visit_block(self);
    }
}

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

/// Whether `tokens` hold a `?` or a `return`.
fn tokens_leave(tokens: TokenStream) -> bool {
    tokens.into_iter().any(|token| match token {
        TokenTree::Group(group) => tokens_leave(group.stream()),
        TokenTree::Ident(ident) => ident == "return",
        TokenTree::Punct(punct) => punct.as_char() == '?',
        TokenTree::Literal(_) => false,
    })
}

/// Plain code of a call: `?` and `return` hand back `Start::Done`.
struct Plain {
    residual: Ident,
    errors: Vec<syn::Error>,
}

impl VisitMut for Plain {
    fn visit_expr_mut(&mut self, expression: &mut Expr) {
        visit_mut::visit_expr_mut(self, expression);
        match expression {
            Expr::Try(tried) => {
                let operand = &tried.expr;
                let residual = &self.residual;
                *expression = parenthesized(quote_spanned! {tried.question_token.span=>
                    match ::luminus_rules::tried(#operand) {
                        ::core::ops::ControlFlow::Continue(#residual) => #residual,
                        ::core::ops::ControlFlow::Break(#residual) => {
                            return ::luminus_rules::Start::Done(::luminus_rules::residual(#residual));
                        }
                    }
                });
            }
            Expr::Return(returned) => {
                let value = match &returned.expr {
                    Some(value) => value.to_token_stream(),
                    None => quote!(()),
                };
                *expression = parenthesized(quote_spanned! {returned.return_token.span=>
                    return ::luminus_rules::Start::Done(#value)
                });
            }
            _ => {}
        }
    }

    fn visit_expr_closure_mut(&mut self, _: &mut ExprClosure) {}
    fn visit_expr_async_mut(&mut self, _: &mut ExprAsync) {}
    fn visit_item_mut(&mut self, _: &mut Item) {}

    fn visit_macro_mut(&mut self, mac: &mut Macro) {
        if !tokens_leave(mac.tokens.clone()) {
            return;
        }
        let mut inner = Plain {
            residual: self.residual.clone(),
            errors: Vec::new(),
        };
        let rewritten = rewrite_arguments(mac, "a `?` or a `return`", |argument| {
            inner.visit_expr_mut(argument);
        });
        self.errors.extend(inner.errors);
        if let Err(error) = rewritten {
            self.errors.push(error);
        }
    }
}

/// Code of a coroutine: each `.await` starts its operand and waits for
/// it, and a loop whose body awaits keeps a `Copy` iterator.
struct Waits {
    run: Ident,
    errors: Vec<syn::Error>,
}

impl VisitMut for Waits {
    fn visit_expr_mut(&mut self, expression: &mut Expr) {
        let loop_awaits = matches!(expression, Expr::ForLoop(looped) if holds_await(&looped.body));
        visit_mut::visit_expr_mut(self, expression);
        match expression {
            Expr::Await(awaited) => {
                let run = &self.run;
                let operand = &awaited.base;
                let value = Ident::new("value", Span::mixed_site());
                let waiting = Ident::new("waiting", Span::mixed_site());
                // The yield is written where the writer wrote `.await`, so
                // that what is kept across it is named there.
                *expression = parenthesized(quote_spanned! {awaited.await_token.span=>
                    match ::luminus_rules::Waitable::start(#operand, #run) {
                        ::luminus_rules::Start::Done(#value) => #value,
                        ::luminus_rules::Start::Waits(#waiting) => {
                            yield ::luminus_rules::Pushed;
                            ::luminus_rules::taken(#run, #waiting)
                        }
                    }
                });
            }
            Expr::ForLoop(looped) if loop_awaits => {
                let over = looped.expr.clone();
                *looped.expr = Expr::Verbatim(quote_spanned! {looped.for_token.span=>
                    ::luminus_rules::loop_over(#over)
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
            errors: Vec::new(),
        };
        let rewritten = rewrite_arguments(mac, "an `.await`", |argument| {
            inner.visit_expr_mut(argument);
        });
        self.errors.extend(inner.errors);
        if let Err(error) = rewritten {
            self.errors.push(error);
        }
    }
}
