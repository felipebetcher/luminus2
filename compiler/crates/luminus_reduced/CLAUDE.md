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
  its form and one field; how they are made from the tree; and whether
  nothing in each runs where it stands, answered once for each node as
  they are made, since it is asked at every level of a nested entry.
- `statement`: `Statement`, through which a statement's nodes, their
  children and their texts are read. A `Node` is counted from its
  statement; a `Name` and a `Literal` are texts of the statement. A name
  nobody wrote reads a word no program can write, `(1)`, and its origin
  is the written node it stands for.
- `form`: the forms, each read from a node in O(1). A reader matches on
  these. A name, a literal, an operator, a mark, whether a part is
  written: each is a field of its form, and no reader of a form reads a
  token. Each question asked of a form is a method beside its enum, with
  a `match` that names every variant: what a form names, the operand,
  the constructor and the call it is, a path, what gives an expression
  its type (`TypeSource`), the function it writes (`FunctionWritten`),
  the part with ends of its own it is (`PartWithEnds`), what a postfix
  does to a place, what a statement declares (`Declaring`), what a binder
  and a pattern bind, and the patterns inside a pattern
  (`pattern_parts`), which the walks of a pattern loop over. A reader
  elsewhere asks the method, or gives each form a meaning by a `match`
  that names every one; `luminus_cli/tests/structure.rs` refuses a
  `matches!`, an `if let` or a `let ... else` on a variant elsewhere
  (`QUESTIONS`). The tree has forms of its own, read from its own
  layout (`luminus_syntax`, `form.rs`): its names are tokens at places
  in a node where these are texts in a table, its kinds are others, and
  its forms are those before they are merged. `nodes` reads the tree's
  forms and writes these nodes, and `tests/forms.rs` reads each node
  through both. What the two layouts hold alike is written once: a mark
  and the level of an operator are the tree's (`Mark`, `Level`), and a
  node holds a mark by the one coding of `Mark::code`.
- `origin`: where a node and a name were written. The origin of a node
  is the written node it was made from, a table beside the nodes. Only
  what reports reads it, to say where, to write a fix or to quote the
  source; `luminus_cli/tests/structure.rs` lists who else reads it, each
  with its reason (`ORIGIN_READERS`).

The forms are those of the grammar, but where several written forms
have one meaning: there the meaning has one form, and the checker one
path through it. A written node gives one reduced node of its form, or,
where it is one of the forms merged, the nodes of the form it reduces
to, each with that written node as its origin. A node is named by its
place in the array and holds no place in the source, so a node nobody
wrote stands as any other.

The forms merged:

- A constructor is `Constructor`, with its name or none, and its entries
  are always the `Call` after it in an operand. `.(a, b)` is an operand
  of a `Constructor` with no name and a `Call` of the entries; written
  as the primary of an operand, the two head that operand. `T.(a, b)`
  is the operand of `T`, a `ConstructorStep`, the constructor with no
  name of the type on its left, and the `Call`. `T.Some(x)` is a
  `Field` and a `Call`: only the checker tells a field from a
  constructor, by what stands before the dot, at any step.
- A literal is `Literal`, with its kind, a number, a float or a string,
  and its text. A reader asks the kind only where the kinds differ.
- A `function` with no body is `FunctionType`, which has no label, and a
  `Function` always has its body. `function () { body }` is a `Lambda`
  of no parameter, which the checker reads as a function with no binder
  where nothing is expected.
- A pattern among the parameters of a lambda, more than a name or `_`,
  is a parameter of a name nobody wrote, and at the head of the body the
  binding of the pattern to that name: `function (.(a, b)) { body }` is
  `function ((1)) { .(a, b) = (1); body }`. A lambda's parameters are
  names and `_`.
- A block of one value and no statement, where it only groups, is its
  value: `{ e }` gives the nodes of `e` alone (`nodes.rs`, `grouped`,
  which says where). A body, a block under a mark, a block whose value
  is a `type`, a bare name as an entry with no name, and a block that is
  the whole value of a definition, a binding or a write, or the whole
  type a definition declares, keep the block.
- A pattern is a `Binder`, a name or none for `_`, or a pattern that
  takes the value apart, `Apart`, by its `Head`, a constructor with its
  name or none or a tuple, with its fields as entries: `.Some(x)`,
  `.(a, b)`, `(a, b)` and a bare `.None`, which has no field. `p | q` is
  `Alternatives`, which nests as a pattern does ("Patterns nest", and
  "a row reached on two paths has one body", `language/syntax.md`,
  Rows), so a row `p | q { body }` is one row whose sides the checker
  reads, at any depth, in one place. `p as name` is the form of `p` with
  `name` its alias, a field of every form: the node of `as` is read so,
  and the node under it is `p` with no alias. A pattern inside a pattern
  stays inside it.
- A statement `e;` of a block is the binding of `e` to `_`, a `Binding`
  and a `Hole` made from it: `f(x);` is `_ = f(x);`. Two statements stay
  as written, each read through a block that only groups it: a `loop`,
  which is a statement where no value is expected, and a call or a
  `break` of a loop whose body holds it, which ends its path. So
  `StatementForm::Expression` is the value of a block, one of these two,
  or a statement of the top level.

A test of the crate reads each node of the library, the examples and the
tests through the forms its kind is read by, both in the tree and in the
reduced statement, and compares them, stating the reduction of the forms
merged (`tests/forms.rs`).
