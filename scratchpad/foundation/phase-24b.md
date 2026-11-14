# Phase 24b: the cut and the mend by field

The plan, for the coordinator to read.

## The split

What 24b owed is three phases of the size of 24 each: a record cut by
field, an array cut by range and by cell, and a variant in a cell. Each
adds kernel forms with their oracle operators, and each is closed by its
own run. So:

- **24b** (this one): an address as a root and steps, the address of a
  field, the cut and the mend of a record by field with its shell, the
  paths through a cell, the facts but `held_ranges_do_not_overlap`, and
  the three small owes.
- **24c**, where paths meet, keeps its label and place: it is
  independent of the cut.
- **24d** (new): arrays by range and by cell, `held_ranges_do_not_overlap`,
  opening a content that is no constructor of `Content`, and the view of
  a cell of a some-type at its full type. Bytes need a range cut, so it
  comes before them.
- **24e** (new): a variant in a cell and a `match` on an address. It
  stands on 24c (the branches leave different tokens) and on 24d (a cell
  of an array is started as a variant is).
- **24f**: what 24d was, the rest of `Valid` and the moves over bytes.

`phases.md` says each one's owes. I build them in that order unless the
coordinator wants another session for any.

## What the research found

Read in phase 24 (sources at the top of `tokens.rs`): the earlier
compiler (`lus_elab/src/tokens.rs`, `moves.rs`, `memory.rs`,
`facts.rs`; `lus_kernel/src/forms.rs`), VeriFast (`assertions.ml`),
Silicon (`ChunkSupporter.scala`), CN (POPL 2023), Steel (ICFP 2021),
RefinedC/Lithium (PLDI 2021), Verus (`vstd/raw_ptr.rs`).

- **Cut on demand, by footprint inclusion** (CN, VeriFast): a token is cut
  where a request's address is below its own, and mended where the pieces
  cover a request. Neither backtracks.
- The earlier compiler had kernel forms `Field`, `Arm`, `View`, `Cut`,
  `Begin`, `Mend`, `Empty` (3,400 lines) and 8,000 lines of moves. Its
  defects came from address identity spread over seven functions, so each
  new spelling of a range needed a case, and from caches per local that
  went stale six times.

## The design

### An address is a root and steps

`luminus_elaborator`, new module `addresses.rs`, the one place address
identity lives:

```rust
struct Address { root: Value, steps: Vec<Step> }
enum Step { Field { constructor: u32, field: u32 } }   // 24d adds Range and Cell, 24f Bytes and Retype
enum Relation { Same, Below(Vec<Step>), Above(Vec<Step>), Apart, Doubt(String), Stopped }
fn read(check, address: Value) -> Address
fn compare(check, asked: &Address, held: &Address) -> Relation
```

- `read` peels the steps off the address, outermost last. A root that is
  a local is read through an equation in scope that defines it (`index`
  gives `cell` with `Equal(cell, at_cell(at, i))`), so the root is the
  same however the address was made. An equation of addresses one side
  of which is a local defines that local by the other side; of two
  locals, the one bound later is defined. The links are read where the
  request stands, from the equations then in scope, so an equation that
  came after a token moves it as one before does, and nothing is kept
  that a later equation could leave stale.
- `compare` reads the roots by conversion and the steps pairwise: a field
  by its constructor and number, and in 24d a range or a cell by decided
  arithmetic. `Below` says the token covers the request, `Above` that the
  token is a piece of it, each with the steps between.
- The tokens of the scope are kept by the root of their address as
  written (`unify.rs`, `Hypotheses`, which keeps them by head today): a
  token with an address under its root, any other under its former. A
  request reads the tokens of its root and of every local the equations
  in scope define under it, of every former: accesses and shells alike.
  Only where none answers does it read the other roots, by decided
  equality as today, for LUS4008 and for where the token went.
- What this does not read: two addresses equal by an equation neither
  side of which is a local, as `Equal(at_cell(a, i), at_cell(b, j))`.
  Where pieces under both answer one request, the request takes those of
  its root alone, and asks the others only where none answers. Such
  equations are of ranges and cells, so 24d owes them, as links between
  steps of two roots.
  `held_at` and the walk of the whole scope go; `same_address` and
  `decided_address` become `compare` on roots.
- The roles of a former's arguments (address, part, content) are read
  once a former and kept by it.

Time: a request costs the tokens at its root, each `O(steps)`
comparisons; one with no answer costs the tokens of its former. Space:
one entry for each token in scope.

### The kernel: three forms

Each with its rule in `typing.rs`, both drivers, evaluation, conversion,
quote, freeze and share, an oracle operator that breaks it, and its
reasons in `refusals.rs`.

A value of the kernel is a term in an environment, so the rules make no
type no term wrote: the cell type of a field that mentions others is a
tuple type, and the pieces of a cut a tuple type of accesses. So each
form states its type as a term the elaborator writes through the rules,
and its rule derives what the type must be and compares, by conversion
and by the shape of each part, as a `match` states its motive. The
address of a field is a neutral that eliminates the address by a field,
holding its type, so quote writes it back as the form it was.

- **The frame of a cell type.** A record (a tuple type or a `type` of one
  constructor), or a some-type whose value is a record: then the
  parameters it leaves out come first, and its fields are those of the
  value. A field **mentions** a field or a parameter left out that occurs
  in its type after evaluation, directly or through one it mentions. Its
  **cell type** is its type where it mentions none, and otherwise the
  some-type of what it mentions, in order, then itself (`memory.md`, The
  cells of the fields).
- `Field { at, constructor, field }`: the address of a field in the
  program of the record at `at`, of type `Pointer(cell type)`. An erased
  or `tracked` field has no cell. `constructor` is 0 for a record; 24e
  reads it for a variant. It is a value, compared by its parts.
- `Cut { access }`: of `Access(at, content, part)`, `at` of a frame and
  `content` a constructor of `Content`, it gives the tuple, in order of
  declaration, of `Access(Field(at, 0, i), content_i, part)` for each field
  in the program; each `tracked` field, new, at part 1 its type at the
  content's fields, below it scaled by `part_product` where its former
  has a binder of type `Part`, and refused otherwise; and
  `Shell(at, content, part, taken)`, `taken` naming the tracked tokens
  out whose type is not all there is of them. `content_i` is
  `.Uninitialized`, or `.Initialized` of the field, packed with what it
  mentions. It acts, as a call of a `tracked function` does.
- `Mend { content, pieces }`: the shell and a token for each slot of the
  cut, in its order. Where `content` converts with the shell's, each slot
  holds what that content has, and a `tracked` slot is the token `taken`
  names or of a type that is all there is of it: any part. Otherwise part
  1, `content` is `.Initialized` of the constructor and each slot holds
  its field of it, or every slot is empty and `content` is
  `.Uninitialized`. The fields' agreement is the type of each slot, so the
  kernel compares by conversion only; the elaborator casts where decided
  equality proves it.
- `Known`: the kernel tells `Pointer`, `Access` and `Shell` (with
  `Piece`) apart, and a declared former states that its type is all there
  is of it (`Access`, `Allocation`, `Shell`, `Stake`, `Open`), beside
  what `Former` states today.

### The search plans the moves, then writes them

In `tokens.rs`, `by_address` takes the relation of each token at the
root:

- `Same`: as today: pieces joined, the part split off, a free content
  forgotten, a `Frozen` thawed.
- `Below(steps)`: the token is cut one step at a time, each `Cut` bound
  in front and opened, and the piece at the next step goes on.
- `Above`, or a shell at the address: mended. Each slot of the shell is
  a request of the search, so a piece cut further is mended first; the
  content asked says which mend, and one left open tries the first,
  then the second, the constructor applied to the fields as they are,
  its erased fields the shell's or holes the end of the statement fills.
- Pieces cut from a part are mended into it before parts are joined.

### Paths through a cell

`p.f` of an address reads `Field(p, 0, f)`; `x.f` of a local with an
address is the same through `x.pointer`; `.pointer` after either is the
`Field` term; `mutable p.f = e;` and `mutable x.f = e;` write there. A
field that is a `Pointer` is read and the path goes on through it; a
field whose cell is a some-type is read packed, and the walk goes through
to the value (`some.rs`). An empty cell is cut into empty cells, so a
record is built field by field. A record whose constructor the module
may not write is LUS4022.

### The facts

- `bounded` and `placed` are written right after the binding that brings
  an access in, once for what each speaks of: `placed` once an address in
  scope, `bounded` once a part that is not a closed number. `bounded`'s
  `sized` is decided quietly, and no fact is stated where it fails.
- `apart`, `agree` and `below_frozen` are stated where a problem of
  decided arithmetic or decided equality names what each speaks of in
  both tokens, in front of that statement. Both tokens must be unspent
  where the statement began: one the statement itself already took gives
  no fact there, since its call would take the token twice.
- A fact is a hypothesis of a hole only where the hole speaks of what it
  speaks of (`tokens.md`), read in `decided.rs` where the hypotheses are
  gathered. Two fields of one record are apart by their steps and read
  no fact.

### The small owes

- A part bound in front is named in a message by its text as written,
  and the fault "never used" names a token the search filled.
- The search reads `Check::single` and `TypeClass::single` where it asks
  whether two tokens are one, and holds no rule of its own.
- A fact a statement left with no name is read by the search as a named
  one is.

## Parts, in order

Each part is a commit with its programs (`tests/tokens/`,
`tests/memory/`) and its meetings.

1. Addresses as a root and steps, and the index by root, with no form
   added: the programs of today give what they give.
2. `Field` in the kernel; `p.f.pointer` and `x.f.pointer`.
3. `Cut` and `Mend` with the shell; `p.f`, `x.f`, `mutable p.f = e;`,
   `mutable x.f = e;`, a record built field by field, a tracked field out
   and back, the library's `array_list.lus` as far as fields go.
4. The facts.
5. The small owes, then the closing run.
