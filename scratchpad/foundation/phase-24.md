# Phase 24: the search for tokens

The plan, for the coordinator to read. It is built in parts, A to H, each
committed with its programs, in this order: each part reads what the one
before it built.

## Where the work stands

- A is built: `Check::read_through`.
- B is built but for what E takes (a loop's call and exit). What the
  plan said and the code does differently: a request is answered where
  its call's other arguments end, not where its statement is bound. The
  rule of a call gives last the tracked binders it leaves out and the
  binders their types read (`Argument::Last`, `Check::given_last`), asks
  the driver once where the other arguments ended, where the search
  writes its moves, and asks those binders again after. So a move that
  gives a new value (`thaw`'s part) is in scope of the request's open
  arguments, and no statement is walked twice.
- C: the count of a record used whole or by fields, and `mutable v.f =
  e;` of a local with no address (`records.rs`), are built. Left: the
  address of a field, the cut and mend by field with the shell, `x.f` of
  a cell, a variant in a cell and a `match` on an address.
- G is built: strings and `.pointer` of a constant are checker-written
  externals of `memory.lus` (`text_address`, `constant_address`), each
  with its `Frozen`, which the search reads.
- H: the hole of `Kept` is built. Left: `Plain`, a tag read from a `u8`
  of the scope, bytes before a stretch of numbers, the moves over bytes
  and over cells of `bytes.lus`, `rep` at `Unaligned`, and
  `array_of_plain_is_plain`.
- E: a part that writes a local around it is walked as the value of the
  name it is bound to (the `MatchOnErased` LUS7001). Left: a jump out of
  a block that holds a cell, the loop that carries a cell, the rounds of
  a carried type, the tokens where paths of a `match` meet.
- D and F: not started.

## What the research found

Read, with the sources in the notes below: the earlier compiler's search
(`/Users/me/dev/luminus/compiler`, `lus_elab/src/tokens.rs`, `moves.rs`,
`memory.rs`, `lus_core/src/check/tokens.rs`, 241 commits, 63 of them
fixes), VeriFast (`assertions.ml`), Silicon (`ChunkSupporter.scala`,
`StateConsolidator.scala`), CN (POPL 2023), Steel (ICFP 2021),
RefinedC/Lithium (PLDI 2021), Verus (`vstd/raw_ptr.rs`), Mezzo.

- **No tool backtracks.** Each takes the unique match or refuses (CN by
  linearity and modes, Steel by delaying an ambiguous term until others
  are matched, Lithium by one atom per location). VeriFast and Silicon
  take the first match, and Silicon's answer can depend on a 10 ms solver
  budget. `tokens.md` already asks the unique match.
- **Inputs choose, outputs follow.** The address (an input) chooses; the
  content and the part are read off the candidate (outputs). CN's "mode
  check" and VeriFast's precise predicates are the same rule.
- **Cut on demand, by footprint inclusion** (CN, VeriFast): a record or an
  array is cut where a request's address is below a token's, and mended
  where the pieces cover a request.
- **The earlier compiler's defects** came from two structures. It tried a
  move, undid the statement and elaborated it again, so moves fought
  (cut against mend, split against join) and a counter of 64 moves was the
  only stop. And address identity was spread over seven functions
  (`placed`, `apart_by_path`, `recount`, ...), so each new spelling of a
  range needed a case. Caches per local went stale six times.
- **Loops:** every tool has the program write the invariant of a carried
  permission. `values.md` asks more: the carried type is found by rounds
  that open what differs. Nothing to copy; Liquid Types' least fixed
  point over templates is the nearest (already cited in the README).

## The design, common to every part

- **An address is a root and steps**, read by one function: a field of a
  record (by its number), a cell `at_cell`, a range `at_offset`, the bytes
  `bytes_of`, a narrower cell `retype`. Two addresses are compared step
  by step from the root: the root by conversion, then decided equality; a
  field by its number; a cell or a range by decided arithmetic. The
  answer is one of: the same, below (the token covers the request: cut
  down), above (pieces cover it: mend up), apart, not known. This is the
  one place address identity lives, and a new step is a new variant.
- **Plan, then write; never undo.** For one request the search reads the
  tokens in scope into a model, finds the unique candidate or pieces by
  the comparison above, and plans the moves (cut, split, thaw, forget,
  open, mend, join). Only then does it write them. Nothing is elaborated
  twice. Several requests of one statement are planned in order on one
  model: those exactly one candidate answers first (`tokens.md`, Where
  the search runs).
- **Moves stand in front of the statement that asks.** The requests of a
  statement are answered when its walk ends and before it is bound in its
  sequence, so a move is a statement bound in front, after the calls in
  front that gave the tokens it moves. A call bound in front of its
  statement is a statement of its own and is answered when it is bound.
  This needs one place where a statement is about to be bound
  (`expression.rs`, `writing`, and `front::take`); the stages after the
  search stay where they are. A request still waiting there on an
  unknown that is no open argument is asked again at the end of the
  statement; there only a token as it stands answers it, and a move is
  LUS2002, "write the argument".
- **What is spent is the count's.** A token used on the path to the
  request is no candidate. The count keeps, for each local, where its
  uses stand in its log (`count.rs`), and answers in O(the open
  `match`es) whether one is on the path: a use in an earlier branch of a
  `match` still open is not. No cache of the elaborator holds a token.
- **The address chooses where the former has one.** The address of a
  token type is its first argument of type `Pointer(_)`, read off the
  former's type, and a `Part` argument is taken by part. So `Access`,
  `Allocation`, `Frozen`, `Shell`, `Cell`, `Seen`, `Turn` are chosen by
  their address with no list of names, and `Stake` by all its arguments.
  The moves (`split_part`, `cut`, ...) are names of `library.rs`.
- **Cost.** A request reads the tokens of its former, through the
  hypotheses of the scope kept by head (`unify.rs`, `Hypotheses`); each
  candidate costs a comparison of addresses, step by step, and a decided
  goal only where conversion does not answer. The moves are O(the steps
  between the token and the request).

## A. A list seen as an array, seen through

`Sized` is a cast from the array type to itself, and only `Check::through_sized`
reads through it. The reading readers of a list go through
(`State::constructor_form`, the weak head of `Check`) sees through it, so
no reader can miss it, and `through_sized` goes.

## B. The search

- Requests and candidates as above: named locals, fields of records and
  tuples at any depth where `may_write` lets the constructor be read, the
  tokens of contents (part C), and a `tracked` value whose type leaves one
  constructor, opened in front by a pattern the checker writes.
- Answers: one candidate; several, LUS4020 naming them; none, the request
  built where its type is a tuple or one visible constructor (a call
  written through `read_entries` and `argument`, whose `tracked` fields are
  requests), else LUS4018 with where the token went (the use the count
  holds). An address not proved same nor apart is LUS4008 with the
  counterexample; a budget passed on any candidate is LUS9002.
- By part: a fixed part is split off (`split_part`, and the same moves of
  `Allocation`, `Stake`, `Device`, `Seen`); open requests take all, or a
  half each when one access answers several; parts are joined where more
  is asked than one holds; LUS4019 under no `Splits`, and for part 1 with
  where the rest went.
- `Frozen`: a request that gives its access back as it took it is
  answered by `thaw` where no access answers, and frozen again after.
- `.Uninitialized` asked of a free content: `forget` first (moved here
  from the walk of a write, so every request has it).
- A found token is a slot of the count: "never used" names it.
- The `tracked` result tuple at each exit, and a token of a loop's call
  and exit, are requests of the same stage.
- `p.dereference` and `mutable p.dereference = e;` find their access
  here; the equation `same` of a read is taken apart where the value is
  bound.
- A part bound in front is reached through its `as_written` name.
- The field path through a private constructor of a type parameter
  (LUS4022 today): the search opens only what `may_write` allows, and a
  path reads through another constructor only a field that is copied. A
  field whose class waits on a type parameter is not known to be copied,
  and the same program is written at no cost with the parameter declared
  `free Type`, so it stays refused, with that fix in the error. README
  Open loses the item.

## C. A record is its fields

One model for a record value, a record in a cell and a branch on one:

- **The count.** A record used whole on one branch and field by field on
  another is one use where every `linear` or `tracked` path was used
  (`count.rs`, `BranchesDisagree`).
- **`mutable v.f = e;`** of a local with no address binds `v` again to its
  constructor with the field replaced, checked in one go.
- **The address of a field** and **the cut and mend by field with the
  shell** are built into the kernel (`memory.md`, A record in a cell): the
  address of field `f` of a cell at `at`, of the type of the cell of the
  field (a some-type where the field mentions others); the cut of an
  access to a record whose constructor is visible into an access per
  field in the program, the `tracked` fields of the content and the
  `Shell`; and the two mends. The kernel types each; the search writes
  them as it writes any move.
- **`x.f`, `x.f.pointer` of a local with an address, `p.f` of an address**:
  a read, a write and an address through the field, the access found by
  the cut.
- **A variant in a cell and a `match` on an address**: the branches cut
  the cell at their constructor and cast the access along their
  hypothesis; with no access in scope the tag is read through a shell
  where the layout has a tag shape, else LUS4018 with the fix
  `#[tagged(u8)]`; a scrutinee of another kind is refused by positivity
  under a type of the block (`rows.rs`, `kind`).

## D. Arrays by range and by cell

The cut and mend of `memory.lus` (`cut`, `mend`, `as_cell`, `as_array`,
`spread`, `gather`), with `offset_of_offset` and
`cell_of_offset_range_is_shifted_cell` stated where it cuts, decided
arithmetic deciding which piece a request falls in, and the contents of
the pieces spelled as `memory.md` says. One move of a token of an array
per place in a statement (`tokens.md`, The moves of the checker).

## E. Where paths meet

- **A `match`**: the first branch that falls through fixes the tokens
  every other branch leaves, each asked at the end of the others; LUS4023
  where one differs; an access left with different contents ends with
  the `match` of the scrutinee over them.
- **A loop's carried tokens**: the carried type is the type at the entry
  where it fits; otherwise the rounds of `values.md` open what differs
  (compared from the top, shared and following parts), each round
  checking the body again, with the bound `1 + N(V + 2)` rounds. The
  choice of the token that comes back keeps the most of the request. A
  carried value taken on an exit is the same question.
- **A loop that writes a local with an address** carries its cell: the
  content an erased written variable of the loop and the access over it.
- **A jump out of a block that holds a cell** ends the cell first, at
  each jump (`ended_value`).

## F. What the checker knows of its tokens

The five facts of `tokens.md` (`bounded`, `apart` and
`held_ranges_do_not_overlap`, `agree`, `below_frozen`, `placed`), each a
call written right after the binding that brings its token in, and read
as a hypothesis only where a hole speaks of what it speaks of. `apart` is
what lets decided equality prove two addresses apart.

## G. Strings and the address of a constant

A string literal is one more literal node, its bytes a `Text` in an
erased position, a `Pointer(Text)` that comes with
`Frozen(literal, bytes)`; `.pointer` of a constant is the address of its
value in read-only data, with `Frozen(table.pointer,
.Initialized(table))`. The search reads both as it reads any `Frozen`.

## H. Bytes and the rest of `Valid`

The moves between a cell and its bytes (`as_bytes`, `as_full_bytes`,
`as_value`, `as_uninitialized`, a narrower cell by `retype`); the holes of
`Kept` and `Plain`; a tag read from a `u8` of the scope; bytes written out
before a stretch of `contents(numbers(values))`; `rep` at `Unaligned(T)`;
the literal `0` of `array_of_plain_is_plain` that waits inside the
comparison the end of the definition asks; and `tests/std/bytes.lus`
taking the moves over cells, `array_of_plain_is_plain` and `Unaligned`.

## Tests

Each part adds programs under `tests/tokens/` (the search, parts, frozen,
records, arrays, meeting paths, loops, facts) and `tests/memory/`, a
feature for the search in `features.rs` with the programs its row asks,
oracle operators for each new kernel form (a cut whose field is
mis-numbered, a mend with a foreign token, a shell left out), and the
library files that come within reach checked part by part.
