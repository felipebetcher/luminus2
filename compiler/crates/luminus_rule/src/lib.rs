//! `#[rule]`: a function written with `.await` becomes the coroutine the
//! engine resumes.
//!
//! `fn name(PARAMETERS) -> RETURN { BODY }` becomes
//! `fn name(PARAMETERS) -> impl Coroutine<Reply, Yield = Verb, Return = RETURN> + Clone + Unpin`,
//! a coroutine whose body is BODY, and each `REQUEST.await` in BODY runs
//! the request (itself such a coroutine) until it answers: each verb it
//! yields is yielded on, and each reply handed back to it. The expression
//! before `.await` is found as a path, calls, fields and methods; anything
//! else is put in parentheses first.
//!
//! A crate that writes rules turns on `coroutines` (a rule is one),
//! `coroutine_clone` (a trial copies it) and `coroutine_trait`.
//!
//! Time: O(the tokens of the function).

use proc_macro::{Delimiter, Group, TokenStream, TokenTree};

#[proc_macro_attribute]
pub fn rule(_: TokenStream, item: TokenStream) -> TokenStream {
    let tokens: Vec<TokenTree> = item.into_iter().collect();
    let arrow = tokens
        .windows(2)
        .position(|pair| matches!(pair, [TokenTree::Punct(a), TokenTree::Punct(b)] if a.as_char() == '-' && b.as_char() == '>'))
        .expect("a rule says what it answers: `-> Result<_, Refusal>`");
    let Some(TokenTree::Group(body)) = tokens.last() else {
        panic!("a rule has a body")
    };
    let returns: TokenStream = tokens[arrow + 2..tokens.len() - 1]
        .iter()
        .cloned()
        .collect();
    let head: TokenStream = tokens[..arrow].iter().cloned().collect();
    let signature: TokenStream = format!(
        "-> impl ::std::ops::Coroutine<::luminus_rules::Reply, Yield = ::luminus_rules::Verb, Return = {returns}> + ::std::clone::Clone + ::std::marker::Unpin"
    )
    .parse()
    .expect("the signature of a rule");
    let closure: TokenStream =
        format!("#[coroutine] move |_: ::luminus_rules::Reply| -> {returns}")
            .parse()
            .expect("a coroutine");
    let coroutine: TokenStream = closure
        .into_iter()
        .chain([TokenTree::Group(Group::new(
            Delimiter::Brace,
            awaits(body.stream()),
        ))])
        .collect();
    head.into_iter()
        .chain(signature)
        .chain([TokenTree::Group(Group::new(Delimiter::Brace, coroutine))])
        .collect()
}

/// Each `REQUEST.await` as the loop that runs the request.
fn awaits(stream: TokenStream) -> TokenStream {
    let mut out: Vec<TokenTree> = Vec::new();
    for token in stream {
        let token = match token {
            TokenTree::Group(group) => {
                let mut inner = Group::new(group.delimiter(), awaits(group.stream()));
                inner.set_span(group.span());
                TokenTree::Group(inner)
            }
            other => other,
        };
        if let TokenTree::Ident(ident) = &token
            && ident.to_string() == "await"
            && matches!(out.last(), Some(TokenTree::Punct(dot)) if dot.as_char() == '.')
        {
            out.pop();
            let start = receiver(&out);
            let request: TokenStream = out.drain(start..).collect();
            let run = format!(
                "{{ let mut running = {request}; let mut reply = ::luminus_rules::Reply::Start; loop {{ \
                 match ::std::ops::Coroutine::resume(::std::pin::Pin::new(&mut running), reply) {{ \
                 ::std::ops::CoroutineState::Yielded(verb) => reply = (yield verb), \
                 ::std::ops::CoroutineState::Complete(answer) => break answer }} }} }}"
            );
            out.push(TokenTree::Group(Group::new(
                Delimiter::Parenthesis,
                run.parse().expect("the loop of a request"),
            )));
            continue;
        }
        out.push(token);
    }
    out.into_iter().collect()
}

/// Where the expression before `.await` starts: a path, calls, fields and
/// methods.
fn receiver(out: &[TokenTree]) -> usize {
    let mut at = out.len();
    loop {
        while at > 0
            && matches!(&out[at - 1], TokenTree::Group(group) if group.delimiter() != Delimiter::Brace)
        {
            at -= 1;
        }
        at = generics(out, at);
        let word = at > 0
            && matches!(&out[at - 1], TokenTree::Ident(ident) if !KEYWORDS.contains(&ident.to_string().as_str()));
        if !word {
            return at;
        }
        at -= 1;
        let dot = at > 0 && matches!(&out[at - 1], TokenTree::Punct(dot) if dot.as_char() == '.');
        let path = at > 1
            && matches!((&out[at - 2], &out[at - 1]), (TokenTree::Punct(a), TokenTree::Punct(b)) if a.as_char() == ':' && b.as_char() == ':');
        if dot {
            at -= 1;
        } else if path {
            at -= 2;
        } else {
            return at;
        }
    }
}

/// Before `at`, a turbofish `::<…>` passed over.
fn generics(out: &[TokenTree], at: usize) -> usize {
    let is = |index: usize, char: char| matches!(&out[index], TokenTree::Punct(punct) if punct.as_char() == char);
    if at == 0 || !is(at - 1, '>') {
        return at;
    }
    let mut depth = 0;
    let mut index = at;
    while index > 0 {
        index -= 1;
        if is(index, '>') {
            depth += 1;
        } else if is(index, '<') {
            depth -= 1;
            if depth == 0 {
                return if index >= 2 && is(index - 1, ':') && is(index - 2, ':') {
                    index - 2
                } else {
                    at
                };
            }
        }
    }
    at
}

const KEYWORDS: &[&str] = &[
    "let", "return", "in", "if", "else", "match", "while", "for", "loop", "break", "move", "mut",
    "ref",
];
