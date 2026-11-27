# Unit 41: loops carry types

Branch `unit/41-loops-carry-types`. Rows: a3.18 (`tests/loops/token_invariant.lus`),
a3.24 to a3.27 (`tests/loops/tally.lus`), a2.13 (`tests/loops/exit_opens.lus`),
a3.29 (`scratchpad/foundation/audit/a3/p2/fill.lus`, entries now in the order
of the declaration). With them: the blame of a call that does not fit
(`tests/loops/telescope.lus`, unit 22), a binding that shadows a written
variable passed at a call (unit 12), a `match` with `break`s inside an
expression (unit 62), the 24g items (a token given back in a label's entry, a
token in a field of a carried local), a call that comes back in a `tracked`
function, and `loops.rs` split into writes, labels and loops (`s3 f9`; unit
65 has landed, so it may go now).

## State

- [x] **A, the entry finds the invariants** (landed, `main` 323c2049b):
  a3.18 closed. `loops.rs`, `entry_invariants`, `invariant_type`;
  `signatures.rs`, `SourceBinders::bound_for`, `mark`.
- [ ] **B, the head as a meeting**: on the branch, not landed. `tally` and
  `exit_opens` pass; `net=programs` has two regressions (below), and
  `net=meetings pairs=all` was not run yet.
- [ ] **fill** (a3.29): two causes of its own (below).
- [ ] **C**: the unit 12, 22, 62 and 24g items, the call that comes back in
  a `tracked` function, the split of `loops.rs`. Not begun.

## B as it stands on the branch

- `heads.rs` (new): a `Head` per loop whose carried values have parts.
  `path` records a call (which token answers each carried value with parts,
  the value of each part there); `decide` runs the rounds once the body is
  walked and takes up what they wake (`unify::part_ends`); `opens` solves
  the gate the calls wait on. `loops::turned` makes each call with the
  recorded tokens and the tuple of the parts.
- `loops.rs`: `Layout`/`Place` (written, opened binder, carried, invariants,
  fuel); `Parted`/`parted` (which arguments are parts: not the address, not
  the part, not a type, which say which token it is and stay as the entry
  wrote them over the binders); `part_unknowns` (each part an unknown made
  outside the join statement, a function of the written variables and the
  opened binder); `opened_tuple` (the opened binder holds a field for every
  part, at its type at the entry); `jumped` keeps a call as `Step::Turn`
  while the head waits.
- `walk.rs`: `Step::Turn`, with no statement reserved (a jump ends its
  path) and exempt from "a call that gives a new value must be known where
  its statement ends".
- `unify.rs`, `solved_with`: in Miller's case, an unknown of a deeper scope
  on the other side is solved to the function applied first, before the
  function is pruned (a callee's `= _` binder against a part).
- `meetings.rs`: `kept_most` split into `most`/`keeping_most`; `part_at`,
  `arguments`, `argument_types` public; `decide` adds the parts that name a
  local of the meeting, read once every end is walked.
- `tokens`: `same_part` (conversion, then decided equality; a budget stopped
  is that budget's error), `choosing` (the address and the part).
- `expression.rs`: `Operand::Values`, a tuple of values at the binder's type.

## What is left of B, in order

1. **`concurrency/atomic_region.lus`**: after a loop that never uses its
   `Opened`, the token comes out `Opened(_, _, _, _)`. The exits' meeting
   fixed its opened paths at its first end (`meetings.rs`, `fixed`,
   `inside`) while the parts were still `?k(x, o)`, which names the body's
   binders; `decide` only adds paths. Keep what `inside` found apart from
   what `answered` opened (a field of `Crossing`), and compute `inside`
   again in `decide`.
2. **`memory/locals.lus`, `read_only`**: a read of a cell through a carried
   access needs its content at its statement (LUS2002 at the read), and the
   head decides only once the body is walked. To build: a part a step of a
   statement needs when the statement ends is kept there, the strongest
   candidate, and each call is checked against it by the call's rule (the
   error at the call where it differs): the optimistic round `s3 f5` gives a
   cycle. `syntax.md`, Where paths meet, Cycles, says such a part opens,
   which would refuse this program, so the text changes with it (news for
   the report). Hook: where a statement in a body whose head waits ends
   (`unify.rs`, `settled_statement`), a part a step or an unknown of the
   statement waits on is solved Kept (`heads::solve`) and becomes `Fixed`.
3. `net=programs`, then `net=meetings pairs=all`; `tests/meetings/pairs.txt`
   with `write-table` where a pair gained its statement.
4. The documents: `heads.rs` in the elaborator's `CLAUDE.md` and in
   `compiler/architecture.md` (the row of Meetings: the head of a loop),
   `values.md`, The carried type (a part a step fixes, the address and the
   part that are no parts, the cycle), the top of `loops.rs` (its "Not read
   yet" loses the rounds), a mutant of the oracle that changes a part of a
   carried binder's type (the coordinator's third question), and what the
   structure test asks.

## What `fill` needs (a3.29)

- A token left out at a call of a loop, found given last, is not cast along
  a fact as one written `_` is: `cells()` fails where `cells(access = _)`
  passes (`tokens/mod.rs`, `answered_last` writes the token as it is).
- Its exit asks `Access(buffer, .Initialized(contents(replicate(n,
  value))))`, and the fact `full` gives `append(...) == replicate(n,
  .Initialized(value))`: `contents(replicate(n, v))` against
  `replicate(n, .Initialized(v))` needs a step the library states.

## Learned

- An invariant's type cannot be copied from the entry over the binders: a
  hole in it (`length(...) == n`, proved at `i = 0`) is a proof for the
  entry's values. So the entry's tuple holds the written variables as erased
  fields, and the invariants are walked over them.
- A join point's function is typed under its own name (`join.rs`), so the
  body's binders stand one level past the signature's. An unknown made in
  the signature is read in the body at shifted levels, and nothing can solve
  a callee's unknown to it (`quote.rs`, `unknown`). The result unknown of
  the exits' meeting never meets this: it is solved from outside the body.
  So a part is an unknown made outside the join statement, a function of
  the binders it reads, as Agda's metavariables are.
- An unknown in the type of such a binder (the opened binder's type) makes
  `solve_to_spine` wait. So the opened binder's type is known before the
  body, a field for every part (`s3 f5`'s binder reserved per part), and a
  gate of its own is what calls wait on.
- A net of the tests holds a wake to the end of its statement; the calls
  were then taken up after the join point ended and missed its measure
  (LUS7001 "Recursion"). The decision takes up what it wakes itself.
- A cast of a recorded token in front of a call taken up at the end of a
  body has no statement to stand in. The call is given the token, and
  `expression::checked` casts it in place.

## Answers to the coordinator

**The order of weakening.** Houdini's argument needs the checks to be
monotone in the candidates kept, and ours are not in general: a part's value
at a call may name another part. So the rounds are simultaneous: each round
checks every part under one assignment and moves every part that fails to its
next candidate at once. No order of the parts or of the calls is read; the
order of a part's candidates is the text's (kept, the written variables in
the order of their bindings, opened). Two parts that fail only together both
move. At most the parts times (the written variables + 2) rounds, each the
paths times the parts checks. A check a budget stopped is that budget's error
(LUS9002), so no part opens because something ran out.

**Said by hand.** Every part can be written. A token the loop's list states as
an invariant is found at the entry and at each call and is not carried (part
A), so nothing of it is inferred. `loop tally_loop (items: ghost List(u64),
held: Tally(natural(counted), items))` checks today, and the kernel checks
the entry and every call against that telescope. Nothing is stated only by
the inference.

**Where a path that holds something unsettled would wait (unit 26c).** At a
loop's head a call is a path that waits (`Step::Turn`) on the head's gate,
which the head solves once the body is walked and every part decided; the
call is then made where it stood, with the tokens its path recorded. A path
whose waiting request leaves a name of an unknown type comes to the same
door: the head's record of the path (`heads::path`) reads which token
answers, so where that token's type is still an unknown, the part's value
waits, the comparison fails and the part opens by the rounds. For a
`match`, the result is already an unknown each end waits on (`Step::Meet`);
a meeting that must wait for its paths' claims would be decided where the
last claim settles, not where the `match` is walked. Both read one
comparison, `tokens::same_part`.
