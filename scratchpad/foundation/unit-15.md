# Unit 15: where paths meet in blocks and matches

Decision 1.10 for the end of a block and of a `match`, on `unit/15-5wjppn`.

## What stands on `main` and is used

- `meetings.rs`: the meeting of the ends of a `match` and of a loop's
  exits (anti-unification of the token types, decided once every end is
  walked, the ends waiting on the result as `walk.rs` `Step::Meet`).
- `loops.rs`: `Ends`, `writing_part`, `Rebinding`, the join point and
  `read_under` (a join point's result an unknown under its binders that
  the meeting solves).
- `paths.rs` `leave`: the one way a path leaves a block.
- `places.rs`, `cells.rs`: a read through a cell takes its access and
  gives it back.
- `tokens.rs` `answer`, `unify.rs` `live_held`: what is live at an end.

## Built so far (not committed yet)

- A block is a meeting of one path (`expression.rs`, the two
  `writing_part` calls of `Block` meet where code runs). So a token a
  block gives back, by a call or by a read through a cell, leaves it.
- A local bound to a token by a binding, `kept = p`, holds the token: the
  search and the meetings no longer skip a local with a value
  (`tokens.rs` `sorted`, `unify.rs` `live_held`). The cell's accesses,
  named by the opened fields of a loop's tuple, are still read through
  `live_tokens`, which keeps the skip.
- At an end the search does not take the end's own value
  (`tokens::answer`, `meetings::request`, `kept_most`: `given`).
- A tuple whose type expected is an unknown gives its own type
  (`expression.rs`, `block_value`): an end solves the motive.
- A term the kernel only checks that solves an unknown is bound with its
  type, the same reading for `solve_to` and `fill_unknown`
  (`writer/writes.rs`, `with_its_type` over `Check::inferable_term`).
- A block with no statement of its own lends the statement around it its
  sequence (`Writing::lent`): the name an end gives its value is bound in
  front of that statement and does not move where it began.

Twelve of the twenty-one waits of `tests/meetings/waits.txt` pass;
`meet_tokens_leave.lus` passes but `head_of_path`; `meet_parts.lus`
passes on `main` already.

## To build

1. **The destination of a block, by its node** (`s3 f8`). A part in work
   records the node it ends at; a block, a `match` and a loop that jumps
   hand the record on to the node of their value or of each branch. A
   block asks whether its own node is an end, never whether its type is
   one. `ends_of` and the rewriting of every `Ends` under a loop's
   binders (`join_point`) go. `decided_before` and `decided_if_read` find
   the meeting by the node of the `match`.
2. **A row reached on two paths** (the waits under `under-or-pattern`
   and `under-proof`): its join point's result is an unknown under its
   binders that the meeting solves (`meetings::read_under`, as a loop's),
   in place of deciding the meeting before with nothing crossing. Its
   body, walked once inside the join point, is an end by its node.
3. **An action at the head of a path** (a2.15, `head_of_path`;
   `give().made` of #965): the call bound in front gives its other
   `tracked` and erased fields with no name.
4. **A `match` read back** (a2.12): where the scrutinee is a variable, a
   part the branches leave different is the `match` of the scrutinee
   over what each leaves, and a later `match` on it reads it back.
5. **A `match` on a call refines the expected type** (#965,
   `refine_call_scrutinee`): a scrutinee that is no name is a binding,
   read as such in the expected type. The unit writes the program.
6. **The depth as a type**: the elaborator's scope depth and the
   writer's depth are two types, so one cannot be passed for the other
   (from unit 12; `tests/loops/telescope.lus`).
7. **LUS9003 in `meetings::give`** (24g): a branch no value reaches in a
   `match` whose paths hand on tokens.
8. `paths.lus` `direct` under `through-loop`: to find.

## Shared

- Meetings (`meetings.rs`, `paths.rs`) are built here; units 41 (a
  loop's head) and 42 (logs) build on them. The destination by node
  changes how a part in work tells its ends: units that add a form whose
  value is an end of the part around it register its node.
- `Check::inferable_term` (kernel) is new, read by the writer.
