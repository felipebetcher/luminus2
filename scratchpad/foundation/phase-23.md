# Phase 23: Cells and paths, second part

The plan, for the coordinator to read before anything is built.

## Where things stand

`luminus check --root std=library library`: 120 errors, 54 s. Of the 20
of `memory.lus` and `prelude.lus`, 16 are an `Array(T, n)` where a
`List(Content(T))` is asked or the reverse (`content_at(cells, i)`,
`Access(at, [.Uninitialized; n])`, `Access(at, take(k, cells))`,
`array_length` itself at 2311, `equal_contents_give_equal_arrays` at
3245); 3 are tokens (phase 24); 1 is `malloc`. The 5 of `simd.lus` are
arrays too.

Nothing reads an array: `Check::list` takes a `List` alone, an index step
is LUS9003, the steps of the contents and `Filled` at an array do not
exist, `.pointer` of a local is LUS9003, and `mutable v.f = e;` too.

## What the research found

- **The earlier compiler** (`/Users/me/dev/luminus/compiler`, read by an
  agent) gave an array its own value node and let a list stand for an
  array, and an array for a list, by two coercions in an erased position
  (`lus_kernel/src/cells.rs`, `array_content`, `content_list`). Where the
  length converted the list stood bare; where decided arithmetic proved
  it, the list was wrapped as `Form::Sized(list, proof)`, which evaluated
  to the list. Its defects: a list stood for an array with no length
  check and proved `Equal(0, 5)` (4d0a8d8a4); the kernel searched the
  scope for lengths with its own solver until the `Sized` proof replaced
  it (bcafda865); the closure handed the kernel bare lists (929f452e9).
  A local with an address was `Form::Cell(T)`, a tuple of the address,
  the access and the frame mark, ended by `Form::End(frame, access)` at
  each leaf that gives the block's value; the kernel read the cell twice
  and made two cells (12ae5aa69), and a loop carried the local as a
  hidden state that never wrote the cell (1a8c2ea22). Static memory was
  two externs a definition and a `Let` around `main` for every cell. A
  `match` on an address held the access it read the tag through.
- **What is general.** An array is the list of its cells, and nothing
  else of it is known to the theory: this is the refinement
  `{ l: List(Content(T)) | length(l) = n }` of Liquid Haskell and
  F*, whose values are those of the base type. Forgetting the
  refinement costs nothing and asks nothing; adding it asks the
  proof. So there is one value and two passages, of which only one
  carries evidence.

## A. An array is a list of cells

- **One value.** A value of `Array(T, n)` is a list of `Content(T)`, in
  the kernel and in the checker. `Array(T, n)` fits `List(Content(T))`
  (`convert_fit`, beside a sort and a function type): forgetting the
  length asks nothing. Since a `List(Content(T))` is of class `ghost`, an
  array stands as a list only where nothing runs, which is what
  `memory.md` says, with no rule on positions.
- **The other way asks a proof.** A list where an `Array(T, n)` is
  expected is one new form of the terms, `Form::Sized { cells, length }`:
  its type is `Array(T, n)`, `cells` is checked at `List(Content(T))`,
  and `length` at the type `array_length` states at `cells`, `length(cells)
  == n`, read off the mention of `array_length` the node holds
  (`Known::ArrayLength`, its shape checked as the other known names are).
  So the `length` it reads is the one the trusted equation is about, and
  no program can give its own. Its value is the value of `cells`. The
  elaborator writes it where a list is mismatched against an array (the
  place `.Initialized` is written for a `Content` today), with the length
  a hole decided at the end of the statement: `.Reflexivity` where it
  computes, decided arithmetic otherwise (LUS3001). There is no bare list
  where the length converts: one path.
- **Literals.** `[a, b, c]` where an `Array(T, n)` is expected is the list
  node at `Array(T, 3)`: its items at `T`, where code runs; its value is
  the list of `.Initialized` of each. The node states the type of its
  cells, `List(Content(T))`, so the kernel takes the constructors of
  `List` and `Content` from mentions the term holds (as `Check::list`
  takes `.Prepend` today), and `Known::Content` names `Content` (its
  shape checked). A count other than `n` is the cast of Equal types
  already written (`cast_where_equal`). `[e; n]` at an array is the same
  node with one item and a closed count; its value is one more literal,
  a list of one value repeated (`LiteralNode`), read one copy at a time,
  so `[0; 100000]` costs what `[0; 4]` does.
- **Equal.** At a sort, an array type against another former is `Empty`
  and two array types are the equality of their element types and of
  their lengths, where the rows of a declared former do not give it
  already. Two arrays are compared as their lists;
  `equal_contents_give_equal_arrays` gives `a == b` from them.
- **A list in a left side.** A list literal in the left side of a rule of
  computation is read as the constructors it stands for, as a closed
  `Natural` is (`rules.rs`).

Cost: the fit is one more case of a comparison, O(1) beside comparing
`T`; `Sized` is one node and one decided hole; a literal is O(its items).

## B. The contents of an array

- **The steps of the contents** (`proofs.md`, Contents) are a stage of
  decided arithmetic before a goal is read: each `content_at` and
  `length` of a content brought to a constructor by the steps the section
  lists, each a lemma of the prelude, its condition a goal of the same
  arithmetic; an equation `read == normal` for each step taken is a
  hypothesis, in the order found. Where neither `Equal(i, j)` nor its
  negation is decided, the goal is decided under each, and the proof is
  the `match` on the decision of `i == j` (`ProofPart::Cases`). A bound
  of splits only refuses (LUS9002). `length` of an erased `Array(T, n)`
  is `n` by `array_length`.
- **`Filled` at an array**, with the lemmas of `proofs.md`, `Filled`: a
  list written out, `contents`, `append`, `replicate`, `take`, `drop`,
  `update`, `nth`; a cell `.Uninitialized` is LUS4005.
- **A fact answers.** Where the layout of `T` waits, a fact `Filled(v)`
  or `Solid(T)` in scope answers a hole of `Full`, through the stage of
  hypotheses in scope, a fact of function type included (`unify.rs`,
  `Hypotheses`), and a value in hand is filled by `held(value)`.

## C. Records, paths and refinement

- **One use, whole or by fields.** At the join of branches, a local whose
  slot split in one branch and was used whole in another agrees where
  every `linear` or `tracked` path of it was used: the split slot counts
  as the whole (`count.rs`, `BranchesDisagree`).
- **A path refined.** Where the value a statement opens is a variable
  with no value, its names are new variables and the variable is defined
  as its constructor over them to the end of the sequence
  (`open_statement`, as `take_statement` does). A `match` whose scrutinee
  is fields of records from a name is then the nested pattern on the
  name (`rows.rs`), so `match pair.first` refines `pair.first`, and
  `F(pair.first)` computes in the branch.
- **`mutable v.f = e;` of a local with no address** binds `v` again to
  its constructor with that field replaced, the fields after it that
  mention it checked again in one go; a path of several fields nests.
  The error of a field that no longer fits is at the whole use.

## D. The access at an address (taken from phase 24)

Nothing of a cell runs in a program until a token a call leaves out is
found: phase 22 left every read and write LUS9003, and a local with an
address has no name for its access. So this phase takes the first case
of the search: where a token `Access(at, content, part)` is asked, the
token in scope whose address converts with `at`, taken as it is; and
where `.Uninitialized` is asked of a content of class `free`, `forget`
first. It is the stage of `settle_statement` that has no filler today,
filled with its base case. Cuts, mends, parts, `Frozen`, shells and the
same address by decided equality stay with phase 24, which grows the
same stage. Cost: one look-up by the head `Access` in the hypotheses of
the scope (`Hypotheses`), then a comparison of addresses.

## E. A local with an address

- A local whose `.pointer` is taken in its scope, or whose type holds an
  `Array` not behind a `Pointer` nor in an erased field, is a cell,
  found by the walk of `blocks.rs` that already reads what a statement
  writes.
- **Where it is bound** a built-in form makes the cell:
  `Form::Cell { type_ }` gives the address, the whole access empty and
  the frame mark `Frame(at)`, a `tracked` former the kernel knows; the
  value is then written. The form is no term: one call of
  `Check::reason` where it stands, so the definition is an action
  (rule 6). Evaluation gives the cell new variables of origin
  `Allocated`, as the checker's memory does, so two reads of one term
  are one cell.
- **The end** is `Form::End { mark, access }` at each end of the scope,
  before the value of the block is given: whole (LUS4019), with a
  content `.Uninitialized` or forgotten (LUS4006), an array of free cells
  gathered first. The mark is taken by nothing else: a value of `Frame`
  is refused in the type of a result, a field and a binder of a
  function (it never leaves its frame).
- **Reads and writes** by name are `read`, `move_out` and `write` at its
  address, and `x[i]` is `read_at`, `move_out_at`, `write_at` and
  `index`, each finding the access by D. In an erased position `x` is
  the content of the access found at its address.
- **`x.pointer`** is its address; `x.f.pointer` and a field read through
  the cell ask the cut of phase 24 and stay LUS9003.
- **A loop** whose body writes such a local carries its cell: the
  content as an erased written variable of the loop and the access over
  it, found by D at the entry and at each call of the loop, so a
  counter, an accumulator or a buffer filled in place is written as a
  plain loop. Where the content was full at the entry, the loop states
  it full of the current value (`memory.md`): for an array, `Filled` of
  the carried list, a hole decided at each call. A carried access whose
  type a call changes otherwise than through its content stays phase
  24's ("a token a loop carries keeps its type at the entry").

## F. A `match` on an address

`rows.rs`, `kind`, reads a scrutinee `p: Pointer(T)` as the content of
the access found at `p` by D, without taking it; the term holds that
access, the branches refine the content, and positivity refuses it in a
type of the block. Through a shell (no access in scope) it is phase 24.

## G. Static memory

`name = memory.static(T = A, value = e)` at the top level is a cell of
static memory: `static` is `Known::Static`, the value is computed as a
constant, and the name is an address, a head nothing opens and a value
form, as a declared `Pointer` is (phase 22). Anywhere else it is
LUS2029, "stuck at `static`". The access comes into scope in `main`
(phase 25, `main`), which is where it is read.

## Moved

- **To phase 24, `.pointer` of a constant.** Its address is a value
  form used only through `Frozen(table.pointer, .Initialized(table))`,
  which the search reads: the same reason strings went there.
- **To phase 31, the levels of the program.** They need one rank for
  each level across the blocks of a run, given and checked when the run
  ends: a table of the run, which the order of work of phase 31 owns
  (its owes in `phases.md` state what the table checks). A cell of
  static memory whose type names a level is LUS9003 until then; none in
  `library/` or `examples/` does.

## Tests

- `tests/memory/`: arrays as values, literals, `[e; n]`, a list where an
  array is expected with its length decided and not (LUS3001), `Equal` at
  arrays; the steps of the contents and `Filled`; a local with an
  address, read, written, ended, its errors (LUS4005, LUS4006, LUS4018,
  LUS4019), its definition an action; `x[i]`; a `match` on an address;
  `memory.static`.
- `tests/usage/`: a record used whole in one branch and by fields in
  another.
- `tests/matching/`: a path refined; `tests/elaboration/`: `mutable
  v.f = e;`.
- `waits.txt`: the lines of phase 22 that this phase answers go.
- Meetings: features for the index step and the cell of a local, with
  the programs their rows ask.
- The oracle: operators that break `Sized` (a length not proved), the
  end of a cell (the mark or the access left out), and the access a
  `match` on an address names; `refusals.rs` for each new reason.

## The order

A, then B, then C, then D, E, F, G, each committed with its tests. A
alone should bring `memory.lus` and `prelude.lus` to the tokens and
`malloc`.

## While building

- **A built.** One value; the fit `Array(T, n)` in `List(Content(T))`;
  `Form::Sized` and `Form::Array`; `Known::Content` and `ArrayLength`.
  `Sized` is a cast from the array type to itself that keeps the
  mention of `array_length`: the rules that compare open it, evaluation
  takes it apart as its list, and quote writes it back as `Sized`.
- **A defect of `one_value`, fixed.** It built the tuple of a row of
  `Equal` with the frames its telescope was given before the fields,
  which the rule of a tuple skips: the elaborator wrote a proof the
  kernel refused (LUS7001). Two places read the fields of a record's
  telescope, and only one skipped what was given before them.
- **The class of an array.** `Array` declares `linear Type`; its class
  is that of what it holds, and `free` at length zero. The oracle read
  the declared sort, and its `MarkFree` argument was wrong at arrays.
- **B built, but one case.** The steps of the lengths; `Full` of a cell
  of filled cells; `Filled` by facts, `Solid`, layout and the lemmas;
  the steps of `content_at`, as hypotheses of decided equality. Open: a
  `content_at` read through a local bound to an array whose list is a
  call (`z = update(x, i, 5)`, then `content_at(z, j)`) is not proved;
  the same read written out is. `Full` of a cell stepped to
  `.Initialized(v)` is not shown yet (it needs the content cast along
  the steps). `Filled` of a whole array needs `rep` (phase 23a).
- **D built** (`tokens.rs`): the innermost local that is an `Access` at
  the address asked, searched before the stages that read what it
  fixes, its use logged where the binder stood (`Check::found_at`). In
  `memory.lus` the proofs that waited on a token now stop at what only
  the whole search gives (a tracked result found at an exit): the
  count of errors there grew, none is new in kind.
- **E, decided.** The cell of a local is the call of `cell` and
  `end_cell` of `memory.lus`, with the type `Frame(at)` of its mark, all
  three not public: the rule of a call types them, and the one new rule
  is where a mark may be taken (`Made::frame`, `Check::take_place`,
  LUS4031): by `end_cell` at its `Frame` binder, or by the statement
  that opens what `cell` gave. A part that holds a mark (a `Frame`, or a
  tuple with one in a field) is taken nowhere else, so the mark never
  leaves the frame, and since it is used once every path ends the cell.
  This replaces the built-in forms `memory.md` named. Elaborator, to
  build: a local whose `.pointer` or index is taken in its scope, or
  whose type holds an array, is bound as `(at, access, mark) =
  cell(T)` then `write(at, value)`; the scope maps its name to the cell;
  a read by name is `read`/`move_out` at `at`, in an erased position the
  content of the access found at `at`; `mutable x = e` is `forget` where
  free, then `write`; `x[i]` is `read_at`/`write_at`; the block's end
  ends each cell (`forget` where free, `end_cell`), before its value is
  given and before each jump out.
- **E built (base), dacafdf.** `cells.rs` and `tokens.rs`; `held`
  (`Known::Held`, a name held in the program, `Check::in_hand`); a file
  whose local names `Array` reaches `std.memory` (`writes_cells`), and
  the run names that module (`Program::memory`). Defects met: a block's
  value bound with no end of statement left its tokens unfound when the
  cells ended; a nested block clobbered the mark of the statement
  around it (now kept by node); `Region::cast` dropped a cast of a type
  to itself, which `Sized` is. Not yet: a jump out of a block that
  holds a cell (`ended_value`, LUS9003), the loop that carries a cell,
  `x[i] = e`, a field of a cell (phase 24). A whole array read from
  another local waits for `rep` at an array (23a, `waits.txt`).
- **Left, in order:** the loop that carries a cell and the jump out of
  a block with cells; C (records: one use whole or by fields, a path
  refined, `mutable v.f = e`); F (a `match` on an address); G (static
  memory); the oracle's operators for `Sized`, the frame mark and
  `held` (owed in `refusals.rs`); `x[i] = e` and `index` in tests/std;
  then the closing run and the report.
- **Moved, decided while building.** To phase 24: the model of a record
  as its fields (one use whole or by fields, `mutable v.f = e;`, a field
  of a cell) and a `match` on an address, which is the cut of a cell at
  a constructor: one model with the cut and the mend, built once there.
  To phase 25: `memory.static`, whose access is in scope in `main`.
- **Moved to 24 too: the loop that carries a cell, and a jump out of a
  block with cells.** Each is a token carried across a jump whose type
  the turn changes, which is phase 24's owed "a token a loop carries
  keeps its type at the entry": built twice it would be two
  implementations of one thing.
