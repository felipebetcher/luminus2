# The tidy

What the structure of the compiler's code must keep, read from the text
of `crates/*/src`, the manifests and `architecture.md`, with no build:
`cargo run -q -p luminus_tidy` answers in a second, and
`cargo run -q -p luminus_tidy -- counts` prints the marks counted. It
depends on nothing, so it runs before anything compiles.

- A place excused from a rule is a mark beside the code it speaks of,
  and its rule's count in `src/counts.rs` moves by an edit. Nothing here
  names a path or a crate: a scope is a group of crates, an opt-in is a
  mark, and what stays a list is keyed by a question, a variant or a
  role. A list keyed by a place is rewritten by every move; that is what
  the marks replaced.
- A count that differs is the finding. Where marks went away, lower it;
  where one was added, the mark says why, and a reviewer reads both.
- A refusal of a mark that excuses nothing means the code under it no
  longer needs it, or the mark stands above the wrong line: it goes
  directly above the item, after the item's `///` lines and attributes.
- The scan reads text: comments, strings and character literals are
  blanked first (`text::strip`), and a function is a `fn` and the braces
  of its body. A rule written over that reading says, at the top of its
  module, what it does not see.
- A new rule is its entry in `src/rules.rs`, the module that checks it,
  its rows in `src/counts.rs`, and a refusal shown on a change that
  breaks it.
