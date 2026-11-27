# The record of a block, for the piece that wires it

Stage 2, piece 2, on `feat/block-records`. What the record is, how it
is made, and what the wiring must know. Delete it when stage 2 closes.

## How a record names a member of another block

By a stable path, as rustc does (`DefPathHash`: the path of names with
a disambiguator, `rustc-dev-guide`, incremental-compilation-in-detail,
"stable identity"), Lean does (a constant by its `Name`) and Salsa does
for a tracked struct (a disambiguator per query): never by an address
and never by content.

- A block of a module is the module's name, the name of the first
  member it exports, and how many blocks of that module before it have
  that name (the disambiguator).
- A block that is its shape, a `type` nothing binds, belongs to no
  module and is named by its content: the hash of its words and of the
  names of what it imports.
- A member is its block and its number there.

So two names name one member in a run where they are equal, and a hash
of a part that names its mentions so is the same in every run.

Weighed: a name from the block's own mentions, made relative to the
key, would keep a record standing after a rename of what it mentions.
It needs every resolution of an import slot read and checked against a
table of the blocks reached, since two paths that met in one run may
part in the next; and a content name (Unison) drops every reader of a
block whose body changed. Stable names are sound by construction and
cost one lookup; a rename of a member drops the records that read it.

## Steps

1. A block and what it gives as bytes, and back.
2. The hash of each part of a member.
3. The reads, complete.
4. The key.
