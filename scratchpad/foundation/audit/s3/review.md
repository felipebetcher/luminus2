# Memory, tokens and loops in the elaborator: a review of the structure

Scope: `luminus_elaborator/src/{tokens,cells,contents,valid,arrays,addresses,paths,pieces,meetings,loops,records,usage,some,local}.rs`,
the kernel rules `cells.rs`, `layout.rs`, `rep.rs`, `count.rs`, `holds.rs`, `join.rs`,
against `language/memory.md`, `language/tokens.md`, `values.md` (`loop`) and
`syntax.md` (`match`), and against what `scratchpad/foundation/phases.md` still
owes this part (24d arrays by range and cell, 24e variants in a cell, 24f bytes,
24g the rounds of a loop, 25 static memory).

Probe programs are in `probes/` beside this file; each claim marked
"checked" was run on the built compiler.

The findings come in order of what they simplify or unblock. 1 to 3 are
the shape the next phases (24d, 24e, 24f, 25) will be built in. 4 and 5
replace mechanisms that would otherwise grow one case per library name or
per round. 6 to 9 are smaller.

---

## 1. A path is read in two places, each by special cases; make it one `Place`

**What is there.** The specification defines a path one way: a variable
followed by steps (`.f`, `[i]`, `.dereference`). Each step goes through any
number of `Pointer`s. The path is read where a value is expected, written by
`mutable path = e;`, and gives its address with `.pointer`
(`memory.md`, Paths). The code reads source paths in two places, and each
place combines root kinds and postfixes case by case:

- **Read:** `expression.rs` operand walk, about 1270–1630. First a
  `.dereference` case (1283–1311), then roots and modules, then fields of a
  record written (`records.rs`, 1420–1446), then `.pointer` of a constant
  (1450–1475), then a local with an address, an index (`cells::element`),
  then fields. The refusals sit inside this walk: `p.dereference.f`
  ("a field of a cell", 1306), the address of a field of a local (1597,
  marked "phase 24"), and an index after a field or a call (1619).
- **Write:** `loops.rs::write` (2072–2108) and `written_through`
  (2145–2208). These match on `[Dereference, fields..]`, on `[Field]` of a
  local with no address, and on fields alone. Anything else is not read
  (2103).
- **Address:** `cells::field_address` walks fields alone, and so does
  `addresses::read` when it reads an address back from a value (only
  `Step::Field`, `addresses.rs:41`).
- **Which locals are cells:** `cells::address_taken` (`cells.rs:51`) decides
  this by scanning the syntax after one binding. It runs only for a
  statement binding.

**What is wrong.** Each consumer has its own set of shapes it accepts, and
the sets have drifted apart. Checked:

- `mutable at.dereference.left = 5;` is accepted, but reading
  `at.dereference.left` is LUS9003 (`probes/deref_write.lus`).
- `at[1]` is read through `read_at`, but `mutable at[1] = 5;` is LUS9003,
  although `write_at` exists. `mutable a[1] = 5;` on a local array is also
  LUS9003 (`probes/index_write_local.lus`).
- `b.data[1]`, the `vector.buffer[i]` of `memory.md`, is LUS9003
  (`probes/field_index.lus`).
- A parameter whose `.pointer` is taken is LUS9003, and so is a field of a
  parameter (`probes/param_ptr.lus`). The message speaks of "a field of a
  local" even where no field is written. The rule of "a local with an
  address" is applied only where a statement binds, not at every binder.

Every new step kind must be added to each of these readers, together with
its interaction with every root kind. That cost is paid again by 24d (index
and range steps), 24e (a field of a variant reads the constructor of its
branch, and `mutable p.dereference = .D(...)` starts a constructor), 25
(`mutable name.dereference` of static memory), and the erased reading
(`x[i].pointer` is `at_cell(x.pointer, natural(i))`).

**The better structure.** Read a place from the syntax once, into one value
`Place { root, steps: [Field(n) | Index(node) | Dereference] }`. The root
is a local held in the program, a local with an address, an address, or a
static cell. A step that goes through a `Pointer` held in memory inserts
its read there; the specification already says so. Three consumers then
take a `Place`:

- `read`: `read`, `move_out`, `read_at` or `move_out_at` by the class of
  what the place holds, or the content of its access where nothing runs;
- `write`: `write`, `write_at`, or a field write of a record local
  (`records.rs`);
- `address`: `field_address`, `index`, or `at_cell` where nothing runs.

Each consumer matches on the step kind alone. The decision "this binder has
an address" is a property of a binder, made once for every binder kind
(statement, parameter, pattern field, written variable). It does not belong
to the statement walk.

This is rustc's MIR `Place { local, projection: [Deref, Field, Index, ..] }`.
Every read, write and borrow takes it, and a new projection kind is one
case in each consumer, not one case per syntax combination. Cranelift and
LLVM do the same at their level with one address computation for a load and
a store (GEP). `addresses::Address` (root and steps) is already the erased
side of the same structure. The `Place` above is its source side, and the two
should share their step type.

**What it touches.** About 600 lines of `expression.rs` (the path part of
the operand walk), `loops::write` and `written_through` (about 150 lines,
which leave `loops.rs`), `cells::element`, `read` and `written`, and the
detection in `cells::address_taken`. The result is a new `places.rs` of
roughly 500 lines that replaces more than that. `records.rs` stays as it
is, as the write consumer for a record local.

**What it makes easier.** 24d adds `Index` once, with read, write and
address. 24e adds the branch constructor to `Field` once. 25's static cell
is one more root kind. The erased reading is one rule per step. The LUS9003
cases above disappear without each being handled on its own.

---

## 2. Address steps know only fields; give each step kind its relation, cut and mend

**What is there.** `addresses.rs` reads an address as a root and its steps,
and `Step` has one variant, `Field(u32)` (`addresses.rs:39–43`).
`relation` (83–98) compares two addresses syntactically: roots by
conversion, then steps as a prefix by `==`. The search builds on this:

- `tokens.rs::cut_down` (793–815) destructures `let Step::Field(asked) =
  step;` with an irrefutable pattern and cuts with the kernel's `Form::Cut`;
- `mended_at` and `piece_at` (837–1029) mend from a `Shell` found at the
  address.

`addresses::class` (159–189) is a separate union of locals linked by
equations in scope. Only where it fails does the search fall back to decided
equality (`same_address`, 1118).

**What is wrong.** 24d adds steps that are not compared by `==`. A cell
`at_cell(at, i)` lies inside a range `at_offset(at, k, count = m)` when
`k <= i < k + m`; that is decided arithmetic, not equality of steps. Two
ranges can overlap without either containing the other. Their cut and mend
are moves of the library (`cut`, `mend`, `as_cell`, `as_array`), not the
kernel's `Cut` and `Mend`. 24f adds a bytes step (`bytes_of`) and a narrower
cell (`retype`). Each new step needs three things:

- its relation, which can be same, inside, covers, apart, overlaps, or
  undecided;
- its cut;
- its mend.

Today each of the three is written for a field alone, in two files.
`phases.md` 24d already notes "a range and a cell are steps of an address".
The point here is the shape that step should take.

**The better structure.** A step kind provides its three operations:

- `relation(asked, held)` returns `Same | Inside(steps) | Covers | Apart |
  Overlap | Doubt`. A field decides it by number. A range or a cell decides
  it by decided arithmetic over the starts and counts; this is where the
  `held_ranges_do_not_overlap` fact is read.
- `cut_down(token, step)` is the kernel `Cut` for a field and the library
  move for a range, a cell or the bytes.
- `mend_up(pieces, step)` is the kernel `Mend` with its `Shell` for a field,
  and the library mend for the rest.

`cut_down` and `mended_at` then become loops over the steps, with no case
for any kind. The class of an address (`addresses::class`) should be read
from the congruence closure that decided equality already builds
(`luminus_decide`, `closure.rs`), with the tokens of the scope indexed by
e-class. 24d needs `Equal(at_cell(a, i), at_cell(b, j))` to link two roots,
and that is congruence over address terms. A second, narrower union of
locals beside the closure is the "older mechanism beside a newer one" kind
of drift.

VeriFast matches heap chunks through its prover's congruence closure, and
splits and merges an array slice by declared auto-lemmas over offsets. Viper
and Silicon read array permissions as quantified permissions whose
containment the solver decides. Both decide where a request falls by
arithmetic and keep the moves per kind of chunk, which is the split
proposed here.

**What it touches.** `addresses.rs` (200 lines, roughly doubles), and in
`tokens.rs` `cut_down`, `mended_at` and `piece_at` (about 250 lines,
generalized rather than added to). It is best done as the first step of
24d, before the array cases are written beside the field case.

**What it makes easier.** 24d ranges and cells, 24f bytes and narrower
cells, and the pair facts. "A statement moves a token of an array once at
one place" (`tokens.md`, end of The moves) becomes a property of the step
walk instead of a check added beside it.

---

## 3. The moves of a token are chosen by name and are wrong for every former but `Access`; let the library declare them

**What is there.** The search reads the roles of a token type by the type of
the former's binders: the first `Pointer` is the address, a `Part` is the
part, a `Content` is the content (`tokens.rs:415–465`). That rule is general
and right. The moves, however, are fixed by name:

- `halved` (211–234) and `part_taken` (1359–1395) write
  `Name::SplitPart`;
- `joined` (1336–1354) writes `Name::JoinPart`;
- `emptied` and `content_taken` write `Name::Forget`;
- `thawed` and `refrozen` write `Name::Thaw` and `Name::Freeze`.

These names run for any former that has an address and a part.

**What is wrong.** `Allocation`, `Stake`, `Device`, `Seen` and `A.Owned`
also have an address and a part. For them the search writes `split_part`
with the token as `access`, which is a wrongly typed term. Checked: a whole
`Allocation(at)` asked at `part = 1/2` gives LUS2001 "type mismatch" at the
call (`probes/alloc_split.lus`). That is a defect of the compiler shown to
the user as a type error.

`tokens.md` (The moves, the table at lines 407–421) lists one pair of names
per former. `A.Owned` cannot be named at all: its split and join are fields
of an allocator instance (`tokens.md`, A trait with a type in it). So the
specification itself already models "the split of this former" as data the
library supplies, for allocators alone.

The spec also names formers where the code has a general rule:

- `tokens.md:106–111` lists which formers "the address chooses"; the code
  uses the first `Pointer` binder.
- `memory.md:276–281` lists the types that are "all there is of it"; the
  code uses `TypeClass::single`.

The specification should state the rules the code reads.

**The better structure.** One trait of `memory.lus` per kind of move. For
example `Fractional(F)`, holding `split` and `join` and the law that
relates them, with one instance per former: `Access` gives
`split_part`/`join_part`, `Allocation` gives
`split_allocation`/`join_allocation`, and an allocator's `Owned` gives the
allocator's own `split`/`join`. The search finds the instance of a
former's moves the way the table of instances finds an `Order` (`tokens.md`,
The table), or as a fact in scope. It then writes `instance.split(...)`.
`Forgettable`, `Freezable` and the range moves of 2 are further traits of
the same kind.

This is Iris's `Fractional Φ` and `AsFractional`: each predicate declares
that it splits, and the proof mode splits any of them by one rule. It is
also Rust's lang items and Rocq's `Register`, where the library says which
of its items plays a role the compiler reads, instead of the compiler
reading it by spelling. Luminus already has traits, instances and the table,
and `Allocator` already carries `split` and `join`. So this is a mechanism
the language has, applied to the moves, not a new one.

**What it touches.** `tokens.rs` `halved`, `part_taken`, `joined`,
`emptied`, `content_taken` and `thawed` (about 300 lines, each written once
over an instance). `library.rs` drops the move names. The library files
(`memory.lus`, `device.lus`, `invariant.lus`, `atomic.lus`) gain the
instances. In `tokens.md` the table of moves becomes the traits and their
instances. Small to medium.

**What it makes easier.** Every token with a part splits and joins with no
compiler change, `A.Owned` included, which today has no path at all. 24d's
range moves and 24f's bytes moves become instances, not names.

---

## 4. The steps of contents, lengths and filled cells are tables of lemma names; let the library mark its lemmas as steps

**What is there.** `contents.rs` holds three tables keyed by the head of a
list, each mapping that head to a lemma by name, with its own argument
order:

- `length_step` (464–503): `append`, `replicate`, `take`, `drop`, `update`,
  `contents`. Each maps to its length lemma with arguments reshuffled, for
  example `(Name::Take, [held, count, items]) => (LengthOfTake, [held,
  items, count])`.
- `content_steps` (573–718): `content_at` over the same heads, each with its
  own side condition decided inline.
- `cells_filled` (223–357): `FilledCells` over the same heads.

`valid.rs` reads another set of single lemmas by name
(`numbers_at_read_as_integer`, `read_cells_make_valid_array`,
`retyped_address_is_bounded`, and so on). The two files read 66 of the 295
names of `library.rs`. About 45 of those 66 are lemmas or list heads that
are there only for these tables. The specification names the heads
itself (`memory.md:433–438`: "`.Nil`, `.Prepend`, `[e; k]`, `append`, `take`,
`drop`, `update`, `contents`").

**What is wrong.** A new list function (`reverse`, `map`, `concat`,
`rep_cells`, `numbers`) is invisible to the checker until compiler code
names it and its lemmas, three times. Within each table the code is
"handled by the name of a thing of the library", which `CLAUDE.md` rules
out. Each entry also restates the lemma's argument order, a second copy of
its signature.

**The better structure.** A lemma marked as a step (an attribute, or a
`Computes`-like former in its type) states its conclusion over a head. The
checker indexes these lemmas by that head in the discrimination tree it
already has for rules of computation (`rules_in_force.rs`). Where a goal
reads `length(h(..))`, `content_at(h(..), i)` or `FilledCells(h(..))`, the
checker matches the lemmas on `h`, instantiates them by unification, and
discharges each premise by decided arithmetic, or by `Filled` and
`FilledCells` recursively.

The unconditional length equations
(`length(append(a, b)) == natural_sum(length(a), length(b))`) can simply be
stated as rules of computation, and then the length steps disappear: the
reading sees the sum. Before doing that, check that the rule set stays
confluent with `append` computing on a constructor.

This is how Lean's `simp` uses lemmas tagged `@[simp]` with a discharger
for their side conditions (`omega` here would be decided arithmetic), and
how Dafny states its sequence theory as axioms of a prelude that the solver
instantiates by trigger. Neither compiler knows `append` by name. The trust
does not grow: each lemma is a proof the kernel types.

**What it touches.** `contents.rs` (about 450 lines of tables become a
matcher of about 150), part of `valid.rs`, about 45 names of `library.rs`,
the marks on the lemmas in the prelude and in `bytes.lus`, and
`memory.md`/`proofs.md` (Contents), which state the rule instead of the
list. Medium.

**What it makes easier.** 24d spells the contents of pieces with `take`,
`drop` and `update` and needs their steps; 24f reads bytes through
`numbers` and `contents`. Both become lemmas the library adds, not compiler
cases.

---

## 5. The carried type of a loop (24g): walk the body once with the parts as unknowns, instead of rounds

**What is there.** A loop's join point gets its signature before its body is
walked (`loops.rs::signature`, 1102). Each written variable and each
carried token has its type at the entry, and a call that gives another type
fails. Checked: the `Tally` example of `values.md` is refused
(`probes/tally.lus`, LUS4001). 24g plans rounds:

- check the body, open what differs, check it again;
- give up a round by restoring every log of the elaboration.

`phases.md` 24g asks for a checkpoint of the kernel's region and count log,
of the unknowns, and of every log the elaboration appends to.
`Elaboration` has about 60 crate-public fields (`elaboration.rs:343–500`),
many of them the stacks of one mechanism each (`cells`, `thawed`, `calls`,
`ends`, `meetings`, `loops`, `fronts`, `written_fields`, ...).

**What is wrong.** Rounds re-elaborate the body up to `1 + N(V + 2)` times.
They also need every present and future piece of elaboration state to be
restorable, a tax every later mechanism pays. The project's own principle
is "wait in place of doing again", and `meetings.rs` already applies it to
the acyclic case: the result of a `match` is an unknown each end waits on,
solved by anti-unification once every end is walked, so no branch is walked
twice.

**The better structure.** Apply the meeting's mechanism to the loop's head.
Each part of a carried token's type, at the head of a turn, is an unknown
made inside the join point's telescope. The signature reserves one erased
binder per part, which costs nothing at run time.

The body is walked once. A step that needs a part's value, such as a
`Full(content)` hole or a conversion that would open it, waits on that
unknown, as a step waits today. Each call and exit records its type over
these unknowns, which gives a summary of the body. After the walk,
`meetings::differing` (anti-unification) decides each part over the
summary:

- **kept**: the unknown is solved to the entry value;
- **following**: solved to the binder of the written variable it follows;
- **shared**: solved to one common binder;
- **opened**: solved to its reserved binder.

The waiting steps then resume. The fixpoint runs over the summary, in
`O(N·(V + 2))` comparisons, not body walks.

One case remains: a cycle, where a part's status depends on a step that
waits on that same part. There, and only there, the optimistic choice
(keep, then check) is one round. Alternatively the specification can open
the part and say so.

This is the Liquid Types structure (Rondon, Kawaguchi and Jhala, PLDI
2008): constraints are generated once with κ-variables for the unknown
refinements, then solved by a fixpoint over the constraints, never by
type-checking again. It is also Kildall's dataflow over a transfer function
instead of re-interpretation.

**What it touches.** `loops.rs` `signature` and `join_in`; a reserved
erased binder per part; `meetings.rs` `differing` and `kept_most`, reused
as they are. `values.md` The carried type needs a new Rounds paragraph and
cost bound: "the body is checked once; a part a step waits on and that
waits on that step is opened". Large, but it replaces the rounds, and with
them the checkpoint of all the elaboration's state. Grouping `Elaboration`'s
fields by mechanism, each group owned by its module, is still worth doing:
`compiler/CLAUDE.md` says a type that holds an invariant has no public
field.

**What it makes easier.** 24g's tokens that change by a step each turn, the
`Effects` invariant (`append(did, t)`), and a cell's content that a loop
fills, all without a second walk of any body. Nested loops no longer
multiply their rounds.

---

## 6. `Layout` is numbered three times, and its walk is written twice

**What is there.** The constructors of `Layout` and the kinds of a scalar,
by number, are copied in three modules:

- `layout.rs:63–83` (`usize`);
- `rep.rs:40–58` (`u32`);
- `valid.rs:64–81` (`u32`, a subset).

`valid.rs::value_here` (818–969) and `chosen_record` walk a layout to read
bytes back into a value, which is the inverse of `rep.rs`'s walk.
`Known::Layout` already checks that the library's `Layout` has the twelve
constructors in that order.

**What is wrong.** One fact (which number is which constructor) is held in
three places, and the reading of a layout node is written twice.

**The better structure.** One decoder in the kernel,
`Check::layout_node(value) -> Option<LayoutNode<U>>`, an enum with one
variant per constructor and its fields. `layout.rs` builds layouts,
`rep.rs` reads them, and `valid.rs` reads them through the decoder. Small:
about 100 lines removed.

The backend's own layout and LUS9003 on disagreement are a cross-check
that `memory.md` (Size and alignment) asks for, and should stay.

---

## 7. The elaborator recognizes memory formers by name and by position; the kernel already knows them

**What is there.** The kernel states `Memory::{Pointer, Access, Shell}`,
`Known::Content` and `Known::Frame`, each checked for shape, and reads them
through `access_parts`, `shell_parts` and `content_value`
(`kernel/cells.rs:455–502`). The elaborator recognizes the same formers
again by `library_member_of(Memory, Name::X)` and pointer equality:

- `tokens.rs`: `former_is` (475), `shell_head` (818), the heads in
  `opened_content` (357) and `piece_at` (1002), `is_empty` (1587,
  `constructors.first()`), `access_holding` (1774, `constructors.get(1)`),
  and a second `access_parts` (1817, arguments 1 and 2 by position);
- `addresses.rs:192`: `is_address_type`;
- `cells.rs:488`: `initialized`;
- `pieces.rs:45`: `constructor_at(Content, 0 | 1)`.

Small helpers are also written twice: `library_value` (`contents.rs:419`,
`measure.rs:495`), `library_in` (`cells.rs:453`, `operators.rs:182`), the
test "class `free`" four times, and the LUS4006 refusal with its `forget`
move twice, word for word (`tokens.rs` `emptied` 969–998 and
`content_taken` 1538–1584).

**The better structure.** The elaborator asks the kernel: `known_applied`,
`access_parts`, `shell_parts` and `content_value` are already public. One
`forgotten(held)` holds the rule of forgetting. Small: about 200 lines
removed, and nothing left to drift.

---

## 8. An end of a part is told by the identity of its expected type

**What is there.** `loops::ends_of` (496–503) finds which part in work a
block ends by comparing `ends.result.type_() == expected`. `loops.rs` says
"nothing is listed". The cost of this shows in `join_in` (1034–1053): while
a loop's body is walked, every entry of `ends` has its result and value
rewritten under the loop's binders, and restored afterwards, so that the
identity still holds.

**What is wrong.** The control-flow context (which part a path ends) is
carried inside a type, so any rewriting of the type (rebinding, the
unknowns of 5, the variants of 24e) must keep that identity, and a stack is
patched to keep it.

**The better structure.** Pass the destination explicitly with the walk of
a block: which part it ends, or none. rustc's MIR builder threads a
destination and an end block through each lowered expression, and Lean 4's
`do` elaborator keeps its jump targets in its context. `paths::leave`
already decides the way out in one place (`Way`); it would read the
destination from the walk, not from the type. Medium, and mostly in
`loops.rs` and `paths.rs`.

---

## 9. `loops.rs` holds five subjects

`loops.rs` (2398 lines) holds:

- the writes to locals (`Rebinding`, `writing_part`, `write`);
- labels (`label`, `handed_to_label`);
- loops (`loop_`, `join_in`, `call_loop`, `exit`);
- functions in a body that call themselves (`local_recursion`);
- writes through an address (`written_through`).

Its header names the first three only. Once 1 moves the address writes
out, split the rest into `writes.rs`, `labels.rs` and `loops.rs`. This is
mechanical, and it gives each of 5 and 8 a file of its own.

---

## What should stay, and why

- **The search reads the roles of a token type by the types of its
  binders** (`tokens.rs::read`): no list of formers, so a new token with an
  address is searched by its address with no change. The specification
  should say this rule instead of listing formers (see 3).
- **Every move is a `tracked function` call written in front of its
  statement**, which the kernel types and counts as any call (`moved`,
  `front::opened`). The kernel trusts no search. That is the oracle
  principle, and it is what lets 3 change which function runs without
  touching the kernel.
- **The cut and the mend of a record are kernel forms, and `cut_pieces` is
  derived once by the kernel**, which both rules compare against
  (`kernel/cells.rs:566`). The elaborator writes the type the form states
  (`pieces_type`) because a value is a term in an environment. That is the
  same reason a `match` states its motive, and it is consistent.
- **What a path spent is answered by the count's log** (`Check::spent`,
  `count.rs`), so "used" has one definition for the count, the search and
  the meetings. The single event log replayed by several analyses (uses,
  rule 6, constants, what may not end) is the right structure for an
  elaborator that walks out of order. Only the file is large.
- **Meetings wait instead of walking twice** (`Step::Meet`), and they open
  parts by anti-unification (Plotkin and Reynolds 1970). That is right, and
  5 extends it to loops.
- **Join points and labels in the kernel** (`join.rs`; Maurer et al. PLDI
  2017, Kennedy ICFP 2007): a flat sequence however many jumps there are,
  each call of a loop a jump.
- **An address read as a root and its steps, with tokens indexed by root**
  (`addresses.rs`, `unify::tokens_at`): the right base for 2. Only its
  `Step` type and its `relation` are too narrow.
- **`layout` computed by the kernel as `Known::Layout`**: the one place a
  type becomes data (rule 3); and `holds.rs`'s grammar of field paths
  (access graphs).
- **A local with an address as `cell`/`end_cell` calls, its mark taken only
  by `end_cell`**, so each path ends a cell once by the count, and
  `paths::leave` as the one point a path leaves a block.
- **`records.rs` for a record local with no address**: fields kept beside
  the local and rebuilt whole on use. It is a different layer from a record
  in a cell, as `memory.md` (Records) says, and it fits 1 as the write
  consumer for such a local.

---

## Defects found while probing (follow-ups, not structure)

- A token given back by a call that takes no token is never found. Running
  `made0(); done();` with `made0: function () -> (count: Count(0))` gives
  LUS4018 at `done()`, and so does `x = made0(); done();`. A call that
  takes a token as well works (`probes/made4.lus`, `made3.lus`). The same
  cause makes a `tracked type` with a visible constructor fall to Building
  and give LUS2002 "cannot infer `c`" (`probes/bump_plain.lus`).
  `tokens.rs::sorted` (561) skips a local that has a value, which suggests
  the call was taken as a term. `syntax.md` (Blocks) says its `tracked`
  fields come into scope with no name.
- Splitting an `Allocation` by part writes `split_part` on it (LUS2001), as
  described in 3.
- `x.pointer` of a parameter says "the address of a field of a local" where
  no field is written (`probes/param_ptr.lus`).
