# Architecture

The compiler is ten crates. A dependency points down this table, and no
crate depends on one below it.

| Crate | Holds | Depends on |
|---|---|---|
| `luminus_structures` | the structures every crate uses | nothing |
| `luminus_terms` | core terms, their constructors, the frozen block | structures |
| `luminus_kernel` | the rules of the language, once, and the check of a finished definition | terms, structures |
| `luminus_syntax` | tokens and the tree of the source | structures |
| `luminus_diagnostics` | errors as data | structures |
| `luminus_decide` | the search that decides a hole | terms, structures |
| `luminus_elaborator` | the source into terms | syntax, terms, kernel, decide, diagnostics, structures |
| `luminus_cache` | what a run keeps for the next | terms, structures |
| `luminus_backend` | erasure and code | terms, kernel, structures |
| `luminus_cli` | the program `luminus` | all of them |

The elaborator elaborates: it turns the source into terms, searches and
proposes. The kernel verifies: it holds the rules, and a block stands only
through it. Whoever needs a rule calls the kernel. The kernel calls nothing
above it.

## A block

The unit that passes between crates is the block of `language/theory.md`:
one cycle of forward declarations, or one other top-level statement. It is
written in a `TermBuilder` and frozen into a `Block`, immutable and shared
by `Arc`. A block names a member of another block through its own table
of imports, which holds that block, so there is no table of every
definition: a block reaches all it mentions, from any thread, with no lock.

Two types say how far a block has come. A `Block` is proposed: anyone
freezes one, and an elaborator reads those it wrote before the kernel has
answered. An `Admitted` is a block the kernel checked, and only
`Kernel::admit` makes one. What must read only checked definitions, as the
backend and a verdict kept for another run, takes an `Admitted`.

## Who runs the rules

The rules are the methods of `Check<R>` in `luminus_kernel`, and `R: Run`
is who runs them. The kernel's `R` reads a frozen block and its type of
unknowns has no value. An elaborator's `R` reads the builder of the block
it is writing, answers for its unknowns, and is called where a comparison
meets an unsolved one. Both go through the same evaluation, conversion and
telescope, over terms of the builder and of frozen blocks alike.

## The source

`luminus_syntax` turns the text of a file into a `SyntaxTree`: its tokens,
its top-level statements and its syntax errors. The elaborator reads a
top-level statement through a `Statement`, and groups statements into the
blocks of `language/theory.md` itself, since a cycle of forward
declarations is told by the names its members mention.

A place in the source is a `Token` or a `Node` of a statement: the n-th
token, or the n-th node, counted from the start of the statement. It does
not move when text before the statement changes, and the nodes of a
statement whose tokens did not change are the same bytes. A statement
gives the bytes of any token or node in its file, and
`luminus_structures::Lines` turns an offset into a line and a column. So an
error holds a place for as long as it may be kept, and bytes when it is
printed; an edit replaces a range of bytes of the text, and loses nothing
it does not touch, since comments and white space are the bytes between
tokens and never in the tree.

A `SyntaxError` is data: a kind, with what a message needs, and its bytes.
`SyntaxErrorKind::code` gives its number in `language/errors.md`. The
crate holds no text of a message.
