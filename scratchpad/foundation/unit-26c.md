# Unit 26c: a request the deciders cannot answer yet waits

The unit is open. Row 2 landed; row 1 is built on the branch
`unit/26c-moves` and does not land yet. This file is the hand-over: what
is left, what was learned, and what to do next.

## Landed

- Row 2: a comparison whose operands have no type of their own, one of a
  type not known yet, waits as a walk for that type, an equation as an
  order (`operators.rs`, `compared`; `language/values.md`, Operators).
  Program: `tests/operators/orders_waiting.lus`. The role text of
  `numbers_at_read_as_integer` (`roles.rs`) wrote `_ == _`, which now
  waits and never elaborates in a declared type; it says what the
  declaration gives.
- Met on the way and fixed: quote wrote a `match` on a name a statement
  bound to a value as the function of a new variable, where its branches
  state the equation of that name, and the kernel refused the branch
  (FieldCount). `taken_variable` now writes it over a variable only where
  no branch of a constructor states a hypothesis that reads it
  (`luminus_kernel`, `shape.rs`, `states_equation_of`); refused by
  `operators/orders_waiting.lus`, `in_a_block`, and by
  `equality/written_back.lus` under `rows-behind-name`.

## Row 1, as built on `unit/26c-moves`

Program: `tests/tokens/a_request_waits.lus` (the program of
`audit/s4/review.md` §1, two requests at one token in order, a request
never answered, a request answered short). Every program passes there
(`net=programs`, 441); `net=meetings pairs=all` fails on that program
alone, 29 checks (below).

The design, as built:

- `part_taken` asks its two goals through `part_compared` (`moves.rs`);
  where neither is proved and one waits (`Same::Waits`, `Proved::Waits`)
  it answers `Taken::Waits` and writes nothing; the search answers
  `Found::Deferred { held, on }`.
- `search_call` gives a deferred request `tokens/waiting.rs`, `deferred`:
  a statement reserved in front (`front::reserved_local`, which makes no
  use of the name) of the tuple type of two unknown types made outside
  it (`moved_type`), opened at once into two names
  (`front::opened_local`), the token and what the moves leave; the binder
  takes the first name (`moved_token`). The part is a step of the walk,
  `Step::Moves`, kept on the unknown (`walk.rs`, `keep_moves`), its mark
  taken in front of the statement, so its events replay there.
- The token is claimed (`unknowns.rs`, `Claim`, a row taken back with an
  attempt): no candidate list holds it (`request.rs`, `sorted`), and a
  request it would answer, at an address not proved apart, is
  `Found::Blocked` and is deferred the same way, claiming the same token
  after it (`blocking`). A claim counts where its mark stands on the path
  (`index.rs`, `on_the_path`).
- Taken up, the part is a block of its own (`front::body`): the moves
  from where `part_taken` stopped, read at the binder's type (`?A`, which
  the binder fixed), and the tuple of the token and what the moves left
  (`moves_written`). A step that still waits reserves again inside.
- The stage of the search runs at a wake and at the end of the
  definition too, quietly, in an attempt (`unify.rs`, `token`).
- Defects met there, fixed on that branch, each refused by
  `a_request_waits.lus`: a hypothesis whose type was stuck on an unknown
  is entered again once the unknown is solved (`unify.rs`,
  `Indexed::waited`); the index reads the end of a path against where a
  use stands, not where it was logged (`index.rs`, `on_the_path`), since
  the moves taken up stand before later statements though logged after.

## What is left: the meetings

`cargo test -p luminus_cli --test programs -- net=meetings pairs=all
tokens/a_request_waits` on `unit/26c-moves`. Two kinds:

1. The request inside a join point: `under-or-pattern`,
   `rows-behind-name` and their pairs. `left`, taken up after the body's
   join point is closed, takes `h` again (LUS4001 "used here again").
   The body's tokens are handed to the join point (`loops.rs`,
   `handed_locals`), and a handed local stands for the outer one only
   while the join point is in work (`Elaboration::standing_for`,
   `innermost_of`). Taken up later, the search sees the outer `h` beside
   the handed one, and the claim names the handed one. What to look at
   first: whether `elaboration::elsewhere` enters the handed binders so
   that `innermost_of` maps the outer local to them again; if it does
   not, a claim and the candidates must be read through the origin
   (`origin_of`), not the local.
2. Paths that meet: `under-default`, `binding-with-else`,
   `under-waiting-match` in pairs (LUS4023 "this path leaves a token the
   first path does not"). Each path's waiting request leaves the second
   name of its reserved statement, whose type is an unknown until its
   moves are written, and the meeting compares what each path leaves at
   the end of the statement, before any wake. The meeting must wait for
   the claims of its paths: a meeting of paths that hold an open claim is
   a step that waits on the claim's unknown (`meetings.rs`, which already
   makes the result an unknown each end waits on). This is the design
   still to make; `answer` (`tokens/mod.rs`) stops with LUS9004 for a
   request at a meeting that would wait.

Then: `net=programs`, `net=meetings pairs=all`, the structure test, and
land with `./land.sh`. The documents for row 1 are written on that
branch: `language/tokens.md` (A request that waits),
`compiler/architecture.md` (A call), the elaborator's `CLAUDE.md`, the
tops of `tokens/mod.rs`, `index.rs`, `unify.rs`, and a note in entry 34
of `plan.md`.

## Answers to the coordinator's questions, as built

- "Spoken for" is a row of the unknowns table, the claim, taken back with
  every row by an attempt given up; where it counts on the path is read
  off the log by the index, as a use is. It ends when the moves are
  written: the log then holds their use of the token.
- The moves are written into the statement reserved in front when the
  request began to wait, its part marked in front of the statement, so
  the replay counts them before every later statement. No answer follows
  the order of the wakes: a request at a claimed token waits on the
  claim, so the answers follow the source (tuning `Woken` checks both
  orders). A wrong wake, moves taking a token a later statement used, is
  a token used twice in the frozen block, which the kernel's count
  refuses; the oracle's mutants of `a_request_waits.lus` show the kernel
  refusing such uses on its block.
- A request never answered: the unknown it waited on is said where it
  was left out, LUS2002 at the end of the definition, and nothing at the
  call; solved and short, LUS4019 at the call (`never`, `short`).

## Research

Lean 4 (`Elab/SyntheticMVars.lean`, `isStuckTCUnchanged`: an instance
problem retried only once a metavariable its goal read is assigned; the
stuck problem reported at its syntax), Agda (`InstanceArguments.hs`,
`Constraints.hs`: `FindInstance` with a `Blocker`, woken by
`wakeupConstraints`), VeriFast (`assertions.ml`, `match_coef`: equal
takes whole, `0 < t < coef` splits, else no match) and Silicon
(`ChunkSupporter.scala`: `PermMinus`, the shortfall asserted at once).
Taken: the wait on one unknown, woken by its solution; VeriFast's three
outcomes are `part_taken`'s. Differs: neither prover postpones, since its
facts are all known when asked; and a request's moves are statements
that must stand before later ones, so it reserves them.
