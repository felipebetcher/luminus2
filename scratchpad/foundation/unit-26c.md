# Unit 26c: a request the deciders cannot answer yet waits

The plan of the unit while it runs (`units.md`). What stays true moves
next to the code when the unit lands, and this file goes.

## Rows

1. A request whose part the deciders cannot compare yet waits, writes
   its moves once it is answered, and every later request at that
   address sees it. Program: `tests/tokens/a_request_waits.lus`, the
   program of `audit/s4/review.md` §1 (`big = at_most(n = _, ...)`,
   `keep(at = at, p = 1/3)`), accepted.
2. An equation at a type not known yet waits for it as an order does.
   Program: `tests/operators/orders_waiting.lus`, `equation` and
   `decided`. Built: the condition in `operators.rs`, `compared`, that
   let only an order wait is gone; `language/values.md`, Operators,
   says it.

## What it stands on

- The reservation of a statement in front (`Check::reserve`,
  `settle_reserved`; `front::reserved`, `front::settle`), which a call
  or a `match` whose walk waits uses, and which may be settled after
  its sequence ended (the sequence leans on it, `Writing::finish`).
- The walk kept on an unknown (`walk.rs`, `postpone`, `take_up_alone`):
  taken up at its mark (`Check::later`, `resume`), its events replayed
  where it stands.
- The search's index of the log (`tokens/index.rs`): whether an event
  stands on the path to where the search stands.
- The stages at the end of a statement (`unify.rs`, `stages`), where a
  stage that waits hangs on the unknown it waits on.

## Design

**Where it waits.** `part_taken` asks two decided goals, the part asked
the same as the part held, then below it. Where neither is proved and
one waits on an unknown not solved (`Proved::Waits`), the request no
longer stops (LUS9004 today): it is deferred, with the token it will
take of (`held`, after any cut or join already written) and the unknown.

**What it reserves.** The search of a call (`search_call`) gives a
deferred request a statement reserved in front of the call's statement,
of the tuple type `(?A, ?Rest)`, two unknown types: the name is bound
now, and the binder of the call is its first field, a use of the name
counted where the binder stands. So the call is written whole now, and
nothing after it waits on its token. The reserved part is kept as a
step of the walk on the unknown the goals waited on (`Step::Moves`).

**What a later request sees.** The deferred request claims its token:
a row of the unknowns table (`Unknowns`, beside the waits), naming the
token, the mark of the reserved part, and the unknown of the part,
taken back with the table by an attempt given up, as every row is. A
later request whose candidates hold a claimed token, at an address not
apart from its own, waits on the claim's unknown: so requests at one
token are answered in the order of the source, whatever order the waits
are woken in. A claim counts where its mark stands on the path to where
the search stands (`index.rs`, the same test as a use), so a claim in
another branch of a `match` binds nothing. It ends when the part is
written: the moves then use the token, and the log says so.

**When it is answered.** The walk is taken up at its mark when the
unknown is solved, with the front closed as every walk taken up: the
part is a block of its own (`front::body`), whose statements are the
moves `part_taken` writes from where it stopped (the split, or the cast
where the two parts are proved the same), then what the request takes
of the content, and whose value is the tuple of the token answered and
the tokens the moves left. `?A` is the request's type, `?Rest` the tuple
type of the rest. The reservation is settled with the verdict of the
block. A step that still waits is kept again on the new unknown, with
the same reservation: the two goals are asked aside before anything is
walked.

**A request never answered.** The error is the unknown it waited on,
where that unknown was made: the end of the definition says "cannot
infer" (LUS2002) for the oldest unknown left, as it does today. The
call that asked says nothing more: its answer rests on what was never
known. Where the unknown is solved and the part asked is then short,
LUS4019 stands at the call, where the walk is taken up and blamed.

## What the build found and changed in the design

- The binder takes the first of two names the reserved statement is
  opened into at once (`front::opened_local`), not a projection of it:
  the count refuses a field read out of a value whose other field is
  used once.
- The two unknown types of the reserved tuple are of the scope outside
  it: the second read under the first binder, which a field of a name
  fills, is no pattern and never solved.
- The part of the moves is marked in front of the statement
  (`walk.rs`, `keep_moves`), as moves written at once stand: marked in
  the call's value, the replay read the moves inside it.
- `front::reserved_local` gives the name with no use; `reserved` makes
  the use the walk of a call takes.
- At a wake or the end of a definition the stage of the search answers
  or waits, quietly; it builds no tuple of tokens there (a lambda's
  environment answers its own).
- Defects met and fixed at their cause, each refused by
  `tests/tokens/a_request_waits.lus`: a hypothesis whose type was stuck
  on an unknown is entered again once the unknown is solved
  (`unify.rs`, `Indexed::waited`); the index reads the end of the path
  against where a use stands, not where it was logged (`index.rs`,
  `on_the_path`). And in quote, a `match` whose branches state the
  equation of its scrutinee is written over the value
  (`shape.rs`, `states_equation_of`, refused by
  `operators/orders_waiting.lus`, `in_a_block`), and the role text of
  `numbers_at_read_as_integer` says what the declaration gives.
- Met and not fixed (README, Open): `2/3` asked of a part `p` passes the
  budget of the arithmetic where it is short.

## Answers to the coordinator

- "This token is spoken for" is a row of the unknowns table, the claim,
  which an attempt given up takes back with every row; where it counts
  on the path is read off the log by the index, as a use is. Nothing
  must remember to undo it, and it ends by the log: the moves written
  use the token.
- The moves are written into the statement reserved in front of the
  request's statement when it began to wait, so they stand there in the
  term and the replay stands their events there, before every statement
  that came later. No answer follows the order of the wakes: a later
  request at a claimed token waits on the claim, so it is answered after
  the earlier one whatever was woken first, and the tuning `Woken`
  checks every program in both orders. A wrong wake, the moves taking a
  token a later statement used, is refused by the kernel's count of the
  finished statement (the moves' use stands before the later one): the
  test is in the kernel's tests beside
  `the_count_of_uses_is_the_kernels_own`.
- A request never answered: above.

## Research

- **Lean 4** (`Elab/SyntheticMVars.lean`): an instance problem that
  fails is a synthetic metavariable on `pendingMVars`; `recordStuckTC`
  notes the metavariables of its goal, and `isStuckTCUnchanged` skips a
  retry until one of them is assigned. At the end the first stuck
  problem is thrown at its syntax (`reportStuckSyntheticMVar`), with the
  goal and the arguments that are metavariables, and no separate error
  for the metavariable. Taken: a request retried only when what it
  waited on is solved (here the list of the unknown, `unknowns.rs`, as
  for every wait). Differs: Lean's pending problem writes nothing until
  solved, since an instance is a term; a request's moves are statements
  that must stand before later ones, so it reserves them. And the error
  of a request never answered is the unknown it waited on, LUS2002 where
  that unknown was made, which says what to write, not the request.
- **Agda** (`InstanceArguments.hs`, `Constraints.hs`): `FindInstance`
  whose target head is not known is a constraint with a `Blocker`
  (`UnblockOnMeta`), woken by `wakeupConstraints` in `assignMeta`;
  unsolved metas and constraints are each warned at the end. Taken: the
  blocker is the one unknown, the wake is by the assignment. Differs:
  Agda wakes every instance constraint after an instance is solved
  (`wakeupInstanceConstraints`); here a later request waits on the one
  claim it met, so the wakes follow the source.
- **VeriFast** (`assertions.ml`, `match_coef`): the part asked equal to
  the chunk's takes it whole, `0 < t < coef` splits it into `t` and
  `coef - t`, otherwise the chunk does not match; asked of the prover at
  once. **Silicon** (`ChunkSupporter.consumeGreedy`): `PermMin` and
  `PermMinus`, the shortfall asserted non-positive at once, a chunk
  whose permission is proved zero dropped. Taken: VeriFast's three
  outcomes are `part_taken`'s (cast, `split_part`, LUS4019), and the
  rest is the term `part_rest`, as `coef - t`. Differs: neither
  postpones, since their prover holds every fact when it is asked;
  here a fact may read an unknown of elaboration not solved yet, so the
  comparison waits. Silicon's zero rest would let the move be written
  at once; a part is positive here, so the choice between the cast and
  the split waits with the comparison.
