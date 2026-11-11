# The syntax

The tokens and the tree of one file. Nothing here knows a name's meaning,
a type or a term: the grammar of `language/syntax.md`, and no more.

- `parse` makes a `SyntaxTree` from a text. Every text gives a tree, with
  its `SyntaxError`s; nothing else makes one.
- `lexer`, `token`: the bytes into tokens, a kind and a start each.
- `parser`: the tokens into nodes, with a stack of its own and none of the
  thread, and the recovery after an error.
- `tree`: how tokens and nodes are held, and `Statement`, through which a
  top-level statement is read. A `Token` and a `Node` are counted from
  their statement.
- `form`: the forms of the grammar, each read from a node on demand. A
  reader matches on these.
- `error`: a syntax error as data, and the diagnostic it is reported as:
  its message, and its fix where the bytes of the error decide it.

A node of a kind other than `Error` has the whole shape of its form and
no error inside, so a form read from it is whole. A pattern and an
expression share the kinds of their nodes: `Statement::pattern` reads a
node where a pattern stands, `Statement::expression` where an expression
does.

A test of the tree is a text and what its tree must be, in
`tests/syntax.rs`; the library and the examples are parsed there. A text
and the errors it must give is a program of `tests/syntax/`, at the root
of the repository.
