# Unit 34: arrays by range and by cell

The plan of the unit while it runs. Its rows are in `audit/plan/plan.md`,
entry 34.

## What was found

- Today a request whose cells are inside a held array range is
  `not_built` in `cut_down` (`tokens/address.rs`); a request that two
  pieces cover is LUS4018, and one that overlaps a piece is LUS4008.
- `library/memory.lus` already holds the array moves, each proved in
  `model/` (`cut`, `mend`, `as_cell`, `as_array`, `spread`, `gather`,
  rows "same"). It held no trait for them. Three of its own definitions
  fail for want of the mend by range (`arrays_with_parts_above_whole_start_apart`,
  `meet_apart`) and of the cut by cell (`forget_at`).
- Decided equality proves an equation of two contents of an array from
  a hypothesis at `Array(T, n)` and then writes a proof the kernel
  refuses, LUS2001 with no data (`/tmp`-free program:
  `make` gives `Access(at, append(take(k, a), drop(k, a)))`, a hypothesis
  `Equal(T = Array(T, n), append(take(k, a), drop(k, a)), a)`, the result
  asks `Access(at, a)`). Every cast of a piece's content goes through it,
  so it is fixed at its cause first.

## The design

Research: VeriFast (`chars_split`/`chars_join` as auto-lemmas; a
request must start where a chunk starts; no cut of a middle range, no
answer to an overlap), Silicon's quantified chunks (a request is taken
from every chunk that meets it, greedily, until nothing is needed:
`QuantifiedChunkSupport.removePermissions`), Iris (`big_sepL_insert_acc`
gives `<[i:=y]>l` from `take_drop_middle`, three pieces, no wand needed
when the pieces are kept as data).

- **The trait.** `Sliceable(Token)` of `memory.lus`, over the token as a
  function of its cell's type, address, content and part (as
  `Freezable`'s): `cut` at `k`, its converse `mend` over the content it
  was cut from, `cut_first` (an array into its first cell and the rest)
  and `mend_first`, `spread` and `gather`. Its instance at `Access` is a
  definition, `.(cut = cut, mend = mend_cut, cut_first = cut_first_cell,
  mend_first = mend_first_cell, spread = spread, gather = gather)`, each
  field an `external` already proved in `model/` or a definition over
  them with a list lemma of the prelude: no `external` is added, no row
  of `model/README.md` changes. A program's own former with an instance
  is cut as an access is.
- **The cut** (`cut_down`): a range from `f` of `c` cells is `cut` at
  `f` (skipped where `f` converts to 0) and the right piece `cut` at `c`
  (skipped where it converts to the rest); a cell at `i` is `cut` at `i`
  then `cut_first`. The pieces left stay in scope with no name. The
  piece asked is cast to the address asked where the two do not convert
  (decided equality, `cast_to`). The contents are those of the table of
  `memory.md`, At an index.
- **The mend** (in order of address): where no token is at or above the
  address asked, the tokens below it that tile it are found, each by its
  window (start and count relative to the address asked, a cell a window
  of one), chained from 0 by decided arithmetic. The content `A` is the
  one asked, or, where the request leaves it open, the content the
  pieces were cut from with each changed piece applied by its row in
  order of address (`update`, the splice). Each piece is cast to its cut
  of `A` (decided equality: the content rules of the prelude, with the
  take and drop of an `update` added as rules), then the pieces are
  mended from the right, each step `mend` or `mend_first` over the
  suffix of `A` it rebuilds. So the proof that the pieces make `A` is
  the converse of a cut of `A`, the same at every content.
- **Overlap**: a token that holds some of the cells asked and others is
  cut at the edge of what is asked, the inside kept for the mend
  (Silicon takes from every chunk that meets the request). Then every
  pair of steps has an answer: `Same`, `Equal`, `Inside` (cut), `Covers`
  (mend), `Overlap` (cut at the edge, then mend), `Apart`, and only an
  undecided order is LUS4008, with the counterexample.
- **Forgetting at an index** (a4.6, a4.7): a callee binder
  `content_at(C, I) == .Uninitialized` over the content `C` of an access
  request: where it is not proved, the cell at `I` is cut, forgotten
  (`moves.rs`, `forgotten`) and the array mended with `update(C, I,
  .Uninitialized)`; `forget_at` of `memory.lus` is that same definition
  over the cut by cell.
- **Deep tokens** (a5.2): opening at any depth through the cut by field,
  read where the program shows the case.

Where a decider cannot answer an offset yet (an open count), the cut
waits as the request does today (`Proved::Waits`, LUS2002); unit 26c's
waiting request is where these moves would be reserved once it lands
(`tokens/moves.rs`, `part_taken`, the same place).

## Mechanisms stood on

`addresses.rs` (`Step`, `relation`, `step_relation`), `tokens/address.rs`
(`by_address`, `cut_down`, `cast_to`), `tokens/moves.rs` (`instance_of`,
`moved_through`, `forgotten`), `tokens/mend.rs`, `casts.rs`,
`equality.rs`. Added for others: `Role::Sliceable`, the trait and its
instance; `addresses::Relation::Covers` carries the window.

## State

The unit is open. What stands on the branch, landed with it:

- Five defects found on the way, fixed at their cause, each with what
  shows it (`tests/equality/array_contents.lus` holds the first and the
  third):
  - decided equality read a list seen as an array through its cast and
    wrote the list where the array is asked, a proof the kernel refused:
    now a head of its own whose congruence is
    `equal_contents_give_equal_arrays` (`equality.rs`, `seen_node`);
  - the rule of `Sized` took the proof of the length after it left its
    erased position (`cells.rs`), so a decided length in a tracked
    function was LUS4002;
  - `contents::reflexive` mentioned `Equal` through a part read for its
    value alone, an erased mention where the search stood (LUS4002);
  - the writer's function over a variable that has a value since
    (`quote.rs`, `match_over_variable`, `take_over_variable`) was a
    function that runs where it gives a proof, so it captured its scope
    (LUS4028);
  - a decided proof the kernel refuses dropped the two types it differs
    at (`deciders.rs`, `typing.rs`: LUS2001 with data).
  None of these has a type, a lint or a line of the structure test that
  refuses it written again: each is a rule of the count or of the
  writer that only a program shows, and the programs above hold them.
- `Sliceable` and its instance at `Access` (`memory.lus`), a definition
  over proved moves; `as_cell` and `as_array` take their content
  `ghost`. No row of `model/README.md` changes.
- The cut by range and by cell (`tokens/sliced.rs`), called from
  `cut_down`; an address read through an equation of the scope that
  defines its root below another (`addresses.rs`, `read`,
  `defined_below`); the candidates outside the class compared before a
  token above is cut (`tokens/address.rs`, `by_address`).

What is left, in order:

1. The piece a cut gives is cast to the address asked where the two do
   not convert (`by_address`), and that cast fails for
   `(cell, same) = index(at = at, i = 1); write(at = cell, ..)` though
   decided equality proves `Equal(cell, at_cell(at_offset(at, 1, count =
   2), 0))` as a hole (`/tmp`-free: write that hole in a function, it
   passes). `cast_where_equal` returns `Err` (LUS9003 Malformed). Find
   which of `solved_beside`, `differing` or the plan refuses: likely
   `solved_beside`, since the piece's type is written by a call through
   the instance whose `within`/`inside` holes are open until the
   statement ends.
2. The mend in order of address (the design above): a range and a cell
   have no mend yet, so a request at the array after a cut finds only
   the pieces (LUS4018); `arrays_with_parts_above_whole_start_apart` and
   `meet_apart` of `memory.lus` fail for it today, as on `main`.
3. Overlap: cut at the edge, then the mend; `step_relation` already
   answers `Overlap`.
4. Forgetting at an index (a4.6, a4.7: `forgetting_at_index.lus`,
   `paths.lus` lines 18, 25, 31, `tests/memory/cells.lus:22`): the callee
   binder `content_at(C, I) == .Uninitialized`; `forget_at` reaches the
   cut by cell now and stops at item 1.
5. a5.2 (`candidates_deep_cell.lus`): the program needs `Key` stated
   `NoMask` (LUS4025 otherwise, the rule of unit 20), then opening at
   depth.
6. The rows' programs into `tests/memory/`, brought to the rule of
   entries (`luminus check --fix`).

What the documents do not say:

- A ghost statement bound to a call, `c: ghost Content(T) =
  content_at(cells, 0)`, is not read through by decided equality: a
  proof that needs `c` to be `content_at(cells, 0)` needs the equation
  written (`mend_first_cell` writes `same_first`). The defect is in how
  the closure reads a local with a value; not fixed.
- An argument a tracked function gives an unmarked binder of a `ghost
  type` must exist in the program (LUS4001); a content computed from a
  ghost array is given only to a binder marked `ghost`.
- `nice -n 10` in front of every net and whole run (coordinator, load).
