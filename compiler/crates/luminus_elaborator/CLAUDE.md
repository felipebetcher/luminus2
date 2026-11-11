# The elaborator

The source into terms. It searches and proposes: it runs the kernel's
rules with unknowns over the block it is writing, freezes the block, and
the kernel answers whether the block stands. It holds no rule of the
language. Where a rule does not serve it, the rule changes in
`luminus_kernel`.

- `blocks`: the statements of a file grouped into the blocks of
  `language/theory.md`, each after those it mentions.
- `definition`: `elaborate`, one block from its statements to an
  `Elaborated`: the frozen block, the names it gives, the place of each
  member, its diagnostics, what was not checked, and what it read of other
  blocks.
- `expression`: the walk over an expression. Each form asks the kernel's
  rule for it and gives the rule the type of each part.
- `elaboration`: who runs the rules, `Elaboration`: the builder, the scope,
  the unknowns, what waits on them, and the trail of a comparison given
  up.
- `unify`: what the rules call where a comparison meets an unknown, the
  comparisons that wait, and the end of a definition.
- `quote`: a value written back as a term.
- `names`: the names of a file, and what a block gives the blocks after
  it.

An unknown belongs to the scope it was made in and is applied to nothing.
Making one, reading one and checking a variable against its scope do not
cost in the size of the scope; `elaboration.rs` says how.

What is read of the language: definitions with and without a type, forward
declarations, `external`, `type` with parameters, function types,
functions, lambdas, calls, constructors with and without their type before
the dot, `_`, `match` on a constructor at each branch, `self` and `Self`,
and the names of the file. Any other form is LUS9003, "the compiler does
not read this yet". Not there yet: the class of a callee, which says
whether its entries go by name or by position (both are read: `name =` by
name, the rest by position); implicit binders and defaults; statements in
a block; patterns inside patterns and a branch that binds the scrutinee;
the refinement of a `match`; modules. A term in a message is not written:
a mismatch says no more than its code and its place.

A test of what the compiler says of a program is a program of
`tests/elaboration/`. `tests/elaborator.rs` holds what no program shows:
the grouping, the reads, and the site of a value written back.
