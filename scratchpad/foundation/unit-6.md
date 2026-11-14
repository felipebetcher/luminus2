# Unit 6: names and definitions

The plan of the unit while it runs. Rows and programs as
`audit/plan/plan.md`, unit 6, gives them; each program moves into
`tests/` under the folder of what it is about.

## The small rows, in the order built

1. **A label on a `type`** (a1.7, a1.34, `type_label.lus`). The label is
   bound in the body to what `Self` is there: the former, or for a
   `type` over locals the former at them. A label after the word names
   an outer one, so the labels of the `type`s being formed are a stack
   searched innermost first, beside `self_label` of a function
   (`resolve.rs`). It is not in scope in the parameters.
2. **`self` and `Self` where nothing binds them** (a1.8, a2.27,
   `self_in_default.lus`, `modules_self_outside.lus`): LUS1004, "no
   `self` is in scope here", in place of LUS9003 (`expression.rs`,
   `infer_other`). A parameter's default is outside the body, so
   `self` there is unknown.
3. **A write to a name nothing binds** (a2.14, `block_write_unbound.lus`):
   LUS1004 through the one lookup of an unknown name, with its "close to
   it"; LUS2040 stays for a name that is a top-level definition
   (`loops.rs`, both places that say LUS2040 today).
4. **A forward declaration completed with its type** (a1.9,
   `forward_typed.lus`). `definition.rs` takes a definition with a
   written type as the completion of a declaration not yet defined: the
   written type is walked where nothing runs and must convert with the
   declared one (LUS2001 at the written type), then the body is checked
   against the declared type as today (`define_ahead`).
5. **`main`** (a5.41, a5.42, `main_wrong.lus`, `main_none.lus`). Only the
   root module of a build has a `main`, and no command builds yet
   (`luminus build` is unit 56). So the check of a build gets its input
   now and its command later:
   - `Header` says the file is the root module of a build;
     `luminus_cli`'s check takes that file; the runner of `tests/`
     checks a program marked `//~ BUILD` as the root module
     (`tests/CLAUDE.md` gains the mark).
   - LUS6005 at the start of a root module with no `main` (`luminus_cli`),
     and at `main` whose type is none of the three: a function of one
     binder `Effects(.Nil)` that runs, giving `(effects: Effects(_))`,
     `Exited` or `Result` of the two (elaborator, read off the type
     with `Effects` and `Exited` found as `library.rs` finds the names
     of a module of the library today; unit 17 makes them roles).
   - LUS2041 for a mention of `main` in code that runs, a call included,
     and for `self` inside `main`.
   - `tests/std/effects.lus` gets `Event`, `Effects` and `Exited` as
     `library/effects.lus` writes them, so a `main` of each right type
     is a program that passes. Unit 4 adds `exit` beside them.
6. **`external stop: Empty;` accepted** (a1.22, `declared_empty_value.lus`,
   changes.md row 10): the `empty` refusal of `declared_class`
   (`luminus_kernel`, `admit.rs`) goes. Built last but one.
7. **A root named as a bare name** (a2.25, `modules_root_clash`,
   changes.md row 13): LUS1013 at the root as the run was given it. The
   bare names are the `public` names `std.prelude` and
   `std.fixed_integers` write, read off their syntax when `sources.rs`
   reads the files, so the run refuses the root before any file is
   checked. Built last.

## A `type` nothing binds (a1.35)

`unbound_type_shape.lus`, `unbound_type_label.lus`.

**What it is.** A former over the locals it mentions, and those their
types mention, before its declared parameters, as a `type` a block binds
is today (`local.rs`, `over_locals`, `definition.rs`, `type_in_block`);
where it is written it is the former at those locals. Its label names
it in its body (row 1).

**What "one type" is.** Two members are one object in this compiler only
when they are one member of one `Arc<Block>`: the kernel compares
blocks by address (`evaluate.rs`, `same_block`), and so do the builder's
imports, the rules in force and the elaborator's tables. So two `type`s
written alike are one type when they are one block. This is how Unison
names its structural types: a type is the hash of what it is written of,
and a cycle of definitions is hashed as one, so a structural type in a
cycle with a named one is that cycle's.

- **A `type` nothing binds is a block of its own.** When the block that
  writes it freezes, each such `type` (its former and its constructors)
  that reaches no other member of that block is frozen first into a
  block of its own, innermost first, and the block that wrote it
  imports it. `luminus_terms` gets one freeze that takes a set of members
  out into blocks given back by a function, mentions of them becoming
  imports, and gives the map of the members that stay. The elaborator
  renumbers its places and exports by that map.
- **One per shape in the run.** The kernel already holds the run's set
  of admitted blocks, one table shared by the threads of a run and
  frozen under a later one (`Kernel::beside`, `over`). Beside it, a table
  from the shape of a block to the block: its frozen words (freezing
  numbers everything by first appearance, so two builders that write
  the same block freeze to the same words) and its imports by address,
  with the names and `public` of its constructors, which are written in
  the elaborator, as the key. The first to admit a shape keeps it; any
  other gets that block back, and the copy it wrote is dropped. The key
  is compared whole, not by a hash alone, so no collision changes an
  answer. What a block holds is the same whichever thread writes it
  first, so the run says the same bytes.
- **Names beside the structure.** The label is in no table, so two
  `type`s that differ only by it are one block. Constructor and field
  names are what the program reads them by, so they are part of being
  written alike.
- **It belongs to no module.** Any module may build a value of it and
  take one apart: it is no way to hold an invariant, which a named
  `type` holds. `public` before one of its constructors is LUS0005, as
  in a block. Each module that writes the shape lists the block with the
  names of its constructors (`Names::add`), so `constructors` finds them
  through any module that reaches it, the same names through each, and
  `may_write` never refuses one. Where definitions are ranked (LUS2051)
  a shape stands below every module, so no rank reads which module wrote
  it first. A kernel refusal of a shape is said by each module that
  writes it, at its own place: a refused block is not kept in the table,
  and a block that is the same words gets the same answer.
- **Across runs.** `Kernel::finish` freezes the table with the blocks,
  and a kernel `over` them looks there first, so a shape a base of
  `tests/std` admitted is the block a later run gets. The key names an
  import by the block it holds, an address that the base keeps alive;
  when unit 54 gives a block an identity on disk, the key reads that
  identity in its place, and nothing else in the key is an address.
- **A `type` that reaches the block in work.** One that names a member of
  its block, as the label of the `type` around it does in
  `type T { Node(children: type F { Nil, Cons(head: T, rest: F) }) }`, is
  in a cycle with that block, and stays a member of it: one type of that
  cycle, as in Unison. `language/syntax.md`, Inductive types, says this
  and that such a `type` belongs to no module, since "written alike"
  says nothing of a name of its own cycle or of `public`.

Time: the freeze of the members taken out, once each, and a lookup of
their words in the table. Space: one key for each shape of the run.

## What the plan should know

- No row needs a later unit. The command of a build is unit 56's; the
  check of a root module is built here and reached by tests through the
  `//~ BUILD` mark.
- `audit/decisions/changes/syntax1/l3.lus` reads "two such types" as
  also two `type`s a block binds by name (`P = type L { A, B }; Q = type M
  { A, B }`, then `y: Q = x` with `x: P`). The text's "such" follows "a
  `type` that nothing binds", and a named `type` is nominal as at the
  top level, so `l3` stays LUS2001. The report says so.
- Unit 11 moves the fields of `Elaboration`. This unit adds one: the
  stack of `type` labels. Everything else is in `local.rs`, `resolve.rs`,
  `definition.rs`, `luminus_terms` (the freeze) and the kernel (the
  table of shapes).
