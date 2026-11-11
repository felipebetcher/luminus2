# The terms

Core terms for the theory of `language/theory.md`: how a term is held, the
only way to make one, and the block a finished one is frozen into.

- A `TermBuilder` holds the terms of the block being written. Each
  constructor interns, so equal structure with equal names and sites is
  one `Term`. A variable is made from the `Variable` that `bind` gave and
  never from a number.
- `freeze` gives a `Block`: the members of one block of the program
  (definitions, declared members, formers and their constructors) and the
  terms they reach. It is immutable and shared by `Arc`.
- A block holds no number of the run. A mention names a member of its own
  block, or a slot of the block's imports, which holds the other block. So
  there is no signature here: a block reaches all it mentions, and which
  blocks stand is the kernel's to say (`Admitted`).
- `Read` is how a builder and a block are read alike, one form at a time.
  A reader of a block sees no unknown, by type.
- The place in the source is not in a term. A name is in a binder and in
  the table of names of its block. A site is a number of its block on a
  mention and on a sort.

A form whose rule the kernel does not have yet is added as a new tag when
its rule is; `store.rs` lists the layout.

It depends on `luminus_structures`.
