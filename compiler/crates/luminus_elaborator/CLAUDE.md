# The elaborator

The source into terms. It searches and proposes: it runs the kernel's
rules with unknowns over the block it is writing, freezes the block, and
the kernel answers whether the block stands. It holds no rule of the
language. Where a rule does not serve it, the rule changes in
`luminus_kernel`.

- `blocks`: the statements of a file grouped into the blocks of
  `language/theory.md`, each after those it mentions, by a walk that
  knows which names the locals of a statement hide.
- `definition`: `elaborate`, one block from its statements to an
  `Elaborated`: the frozen block, the names it gives, the place of each
  member, its diagnostics, what was not checked, and what it read of other
  blocks.
- `expression`: the walk over an expression. Each form asks the kernel's
  rule for it and gives the rule the type of each part. A block is a loop
  over its statements and is written as one sequence; a pattern that
  takes a tuple or a record apart is a statement that opens it.
- `elaboration`: who runs the rules, `Elaboration`: the builder, the scope,
  the unknowns, what waits on them, and the trail of a comparison given
  up.
- `unify`: what the rules call where a comparison meets an unknown, the
  comparisons that wait, and the end of a definition.
- `quote`: a value written back as a term. A binding in scope is written
  as its name, and a body that is a sequence as a sequence.
- `names`: the names of a file, and what a block gives the blocks after
  it.
- `usage`: what the classes and the count of uses refuse of a statement,
  as diagnostics. The rules log the count while the walk goes; the walk
  says where each part stands in the source, and the log is replayed when
  the statement is whole, since the class of a type may wait on an
  unknown until then.

An unknown belongs to the scope it was made in and is applied to nothing.
Making one, reading one and checking a variable against its scope do not
cost in the size of the scope; `elaboration.rs` says how.

What is read of the language: definitions with and without a type, forward
declarations, `external`, `type` with parameters, function types,
functions, lambdas, calls, constructors with and without their type before
the dot, `_`, `match` on a constructor at each branch, `self` and `Self`,
the names of the file, blocks of statements (a binding with or without
its type, a statement whose value is dropped, a pattern on a tuple or on
a record, patterns inside it and `as`), tuple types, tuples with and
without a type to take, a field of a value, a `match` on a record, a mark
at the head of the type of a binder or of a statement, and `ghost
function` and `tracked function`.
Any other form is LUS9003, "the compiler does not read this yet". Not
there yet: the class of a callee, which says whether its entries go by
name or by position (both are read: `name =` by name, the rest by
position); implicit binders and defaults; a block with no value; a
binding with exits and a pattern in a binding on a type of several
constructors or with an index; a write; or-patterns; a pattern inside a
pattern of a `match` and a branch that binds the scrutinee; the
refinement of a `match`; the equality a tuple with no type states where
two fields hold one local that a later type names; a mark on a
declaration; a field read of a call of a declared function; modules. A
term in a message is not written: a mismatch says no more than its code and its
place.

A test of what the compiler says of a program is a program of
`tests/elaboration/`, and of `tests/usage/` for the classes, the marks
and the count of uses. `tests/elaborator.rs` holds what no program shows:
the grouping, the reads, the site of a value written back, a sequence
written back, and a body of thousands of statements under the default
bound of depth.
