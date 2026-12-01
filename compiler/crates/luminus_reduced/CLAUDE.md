# The reduced form

What the checker reads of the source, between the syntax tree and the
checker. The syntax tree is read here and nowhere else in the checker:
`luminus_names`, the checker's crates and what they hand each other name
the nodes of this crate, never those of the tree.

- `ReducedFile` owns the syntax tree of one file, and makes the nodes of
  a top-level statement once, when the statement is first asked for
  (`file`).
- `nodes`: how the nodes of a statement are held, in one array in
  preorder with the end of each subtree, each with its kind, the bits of
  its form and one field; and how they are made from the tree.
- `statement`: `Statement`, through which a statement's nodes, their
  children and their texts are read. A `Node` is counted from its
  statement; a `Name` and a `Literal` are texts of the statement.
- `form`: the forms, each read from a node in O(1). A reader matches on
  these. A name, a literal, an operator, a mark, whether a part is
  written: each is a field of its form, and no reader of a form reads a
  token.
- `origin`: where a node and a name were written. The origin of a node
  is the written node it was made from, a table beside the nodes. Only
  what reports reads it, to say where, to write a fix or to quote the
  source; `luminus_cli/tests/structure.rs` lists who else reads it, each
  with its reason (`ORIGIN_READERS`).

The forms are those of the grammar, one reduced node for each written
node, so a node is the written node of the same number. A node is named
by its place in the array and holds no place in the source, so a node
nobody wrote stands as any other, with the written node it was made from
as its origin.

A test of the crate reads every form of every node of the library, the
examples and the tests through both the tree and the reduced statement,
and compares them (`tests/forms.rs`).
