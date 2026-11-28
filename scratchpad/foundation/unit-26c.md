# Unit 26c: a request the deciders cannot answer yet waits

Branch `unit/26c-waits`, cut from `origin/main` (d95c22f6). Row 2 of the
entry landed long ago. Rows 1 and 3 are this branch's. Row 1 was built
before on `unit/26c-moves`, weeks behind `main`, and failed the meetings.
What still holds of it is taken by reading it, not by a merge.

## Where it stands

- Part A (row 3) is landed by this branch: `tests/tokens/type_waits_on_a_default.lus`
  passes, and so do `net=programs` and `net=meetings pairs=all`.
- `examples/heap.lus` still fails, and that is part B's to fix. Inside one
  statement, the `else` branch's `close_heap` takes the `Heap` before
  the request for `new`'s `state` is taken up, which waits on the default
  of `A`. The kernel's count refuses the double use (LUS4001). So a
  request whose type waits must claim what it may take, as a request
  whose part waits claims its token: every token whose head its type may
  come to. A later request such a claim could answer waits on it.
- Part B (row 1) is on `unit/26c-waits-b`, ported and with the press
  where paths meet. `tests/tokens/a_request_waits.lus` gives exactly its
  marks. The meetings are not yet run on it.

## The design

The two rows are one design: an unknown left out whose role its type
decides, and the stage that answers it when its type is known. Row 1
adds what a request that waits holds meanwhile: a place for its moves
and a claim on its token.

### Part A: what a binder whose type waits is, and who answers it once woken (row 3)

1. **What a stage may fill is read from the type, not the role.**
   `ValueOpen::of` (`unify.rs`) becomes the one place that says what a
   value stage (the one value of a type, the table, a default) may be
   handed. It reads the class of the unknown's type: `Held::Tracked` is
   never a value open. A type whose class waits is not one yet either,
   and the stage waits on what the class waits on. A `Purpose::Token`
   whose type turned out to hold no token (`instance: A.Instance` once
   `A` is `malloc`) is a value open, and its default is given. This is
   question 4's answer below.
2. **A stage that waited where its statement ended is taken up as at
   that end.** A wake of `Waits::Stages` runs with `Ending::Woken`. Today
   `Woken` takes neither the token stage nor the default. A wake that
   comes after the unknown's statement ended (the unknowns table knows
   this: `unsettled`) runs as `Ending::Statement` does. A wake inside
   the statement stays `Woken` and gives no default early.
3. **The token stage once woken** reads where the request stood
   (`index::stand_at(later)`), as at the end of its statement: a token as
   it stands, no move. A request that needs a move once woken goes to
   part B.

### Part B: a request that waits keeps its place (row 1)

Taken from `unit/26c-moves` (2d333ddc), reread against `main`:

- `part_compared` (`moves.rs`) answers holds, same, below, short, or
  waits on an unknown. Where neither decision proves and one waits,
  `part_taken` answers `Taken::Waits` and writes nothing.
  `request.rs`'s `Same` gets `Waits(Unknown)`.
- `tokens/waiting.rs`: the request reserves a statement in front
  (`front::reserved_local`), of the tuple type of the token and of what
  the moves leave, and opens it there into two names. The binder of the
  call takes the first name. The part of the reserved statement is a
  step of the walk, `Step::Moves`, kept on the unknown, with its mark in
  front of the statement. When the unknown is solved the part is
  written once, at that mark: a block of the moves from where
  `part_taken` stopped, then the tuple.
- The claim (`unknowns.rs`, `Claim`): a row taken back with an attempt.
  It stands at the mark of the moves. No candidate list holds a claimed
  token. A later request that the claimed token could answer, at an
  address not proved apart, waits on the claim (`Found::Blocked`) and
  reserves its moves the same way. So requests at one token are answered
  in the order of the source, whatever order the wakes come in.
- The index reads a use where it stands, not where it was logged
  (`index.rs`, `on_the_path`). A hypothesis whose type waited on an
  unknown is entered again once the unknown is solved (`unify.rs`,
  `Indexed::waited`).

New, for the two failures of the meetings:

- **A request that waits is answered at the latest where its path meets
  another.** An end of a `match`, a call of a loop and an exit all read
  what the path leaves, and the code after them is read under that
  answer. So each is a step that reads where it stands (unit 41,
  Learned). Such a step that needs an unknown's value already has a
  rule: a binding by a pattern asks at last the comparisons its type
  waits on (`unify.rs`, `pattern_asks`, the "last step" of
  `syntax.md`, Unification). The one reader of what a path leaves
  (`meetings.rs`, `left`, and the head's reader at a call) first asks
  at last the comparisons that the open claims on that path wait on,
  then reads. In `a_request_waits` under a `match`, this solves `?n`
  to `k` at the end of the branch, wakes the request, and writes its
  moves before the comparison of what the branch leaves. A request that
  still waits there is LUS2002 for its unknown, where it was left out:
  the same answer as the program `never` without a meeting.
- The join point (the first failure): with the request answered at the
  end of the join point's path, it is no longer taken up after the
  join point closes. To be confirmed on `under-or-pattern` and
  `rows-behind-name` before anything more is built.

### Order and landings

1. Part A alone: row 3, `net=programs`, the structure test,
   `net=meetings pairs=all` (it changes the stages), then land.
2. Part B: port, the program, `net=programs`; then `net=meetings
   pairs=all` on `tokens/a_request_waits`; then pressing where paths
   meet; then the claim of a request whose type waits, with
   `examples/heap.lus`; then everything again, then land.
3. The last landing deletes this file and the entry of `plan.md`, and
   places what holds next to the code.

## Answers to the coordinator

**1. What it reserves, and what refuses a move written later.** It
reserves one statement in front of the call's statement
(`front::reserved_local`, `Check::reserve`). The statement is a tuple of
the token and what the moves leave, opened there into two names. So the
call is written whole now, and nothing after it waits on the binder. The
index sees what the waiting request will take through the claim, which
counts where its mark stands on the path, as a use does
(`on_the_path`). The log gets the uses when the moves are written. The
open entries hold the step (`Step::Moves`) on the unknown it waits on.
What is written once it is answered goes once, into that reservation:
the step is taken up once, at its mark (`check.resume(later)`), and the
walk drops it after. A move written later that names what came after
its place is refused in two places. The unknowns made at the mark have
one maker, which refuses a scope that does not hold their depth. The
kernel refuses a part written in front that was made deeper than its
statement (`typing.rs`, `statement_term`, `Misplaced`). The moves are
read at the scope of the mark (`stand_at(later)`), so a later local is
not in scope to be named.

**2. The meeting.** The meeting needs no case for a request that waits,
and the request does not ride the meeting's decision either. The
meeting is decided once every end is walked, but it is decided where the
`match` stands: the code after it is read under its result
(`writes.rs`, `writing_part`, `meetings::opened_fields`), so it cannot
wait the way the head's parts do. A request that waits leaves a local
whose type is an unknown until its moves are written, and nothing can
compare that local with what another path leaves. So the one reader of
what a path leaves presses the requests open on it, by the rule a
binding by a pattern already follows, before it reads. After that the
comparison is the one it always was. Unit 41's note: "which token
answers at an end is read at the decision, in place of where the end is
walked". That is not needed for this: pressing happens at each end,
where its leftovers are read. I take this road because the alternative
(the tokens of the result as one field of an unknown tuple type, solved
at the decision, and requests after the `match` waiting on it) changes
the core shape of every program with a meeting. It also makes every
request after a `match` able to wait, for a case that the last step of
unification already settles.

**3. Where this is done right.** Lean 4 keeps a stuck instance problem
as a synthetic metavariable and retries it once a metavariable it read
is assigned (`isStuckTCUnchanged`). At a point that must have the
answer it runs the default instances, then reports what is still stuck
(`synthesizeSyntheticMVars`, `postpone := .no`). Agda keeps
`FindInstance` with a blocker and wakes it from `wakeupConstraints`.
GHC keeps wanted constraints and defaults them at the end of a binding
group. Taken: the wait on the unknown its goal read, woken by its
solution (the claim's unknown, the `Waits` of the walk). Also taken:
the point that must have the answer presses it, as Lean's
`postpone := .no` does. Here that point is a meeting, and it presses by
the last step of unification, as a binding by a pattern does. Defaults
last, as Lean and GHC do, is the order of the stages already. What
differs is that none of the three postpones something that takes a
linear resource. Its answer here is moves, statements that must stand
before every later statement that reads the token. Hodas, Cervesato and
Pfenning thread the context through the proof search as an input and
output pair (the IO system of Lolli). The index of this compiler
follows that for each path. A postponed request breaks the threading
unless it holds its output place at once. So it reserves the statement
(its output place) and claims its input (the token). A later request
reads both as if the moves had been written, and the moves are written
into the place that was held. The answers follow the source, not the
order of the wakes, and the tuning `Woken` checks both orders.

**4. Heap built from nothing.** It is the same hole by another way. 26b
closed it by the role: `ValueOpen` is made only for an unknown whose
role is not `Purpose::Token`. On `main` the one-value stage no longer
builds the `Heap`, but the guard still reads the role, and the role is
fixed where the unknown is made, before its type is known. A binder
made with any other role whose type later turns out to be a token's
would be handed to the value stages again. What makes it impossible to
write is that the guard reads the type: `ValueOpen::of` reads the class
of the unknown's type and gives none for `Held::Tracked`, and none
while the class waits. So no value stage can fill an unknown of a token
type, whatever role it was made with (part A, 1). The structure test
lists `ValueOpen::of` as the one maker of what a value stage takes
(`DECIDERS`).

**5. Which programs change their answer.** Expected, to be confirmed by
the nets:
- `tests/tokens/a_request_waits.lus`: accepted where it was LUS9004
  (`late`, `in_order`). `never` is LUS2002, at the `_` left out, where
  it was LUS9004. `short` is LUS4019 at the call, where it was LUS9004.
- `tests/tokens/a_default_token.lus` and `examples/heap.lus`: accepted
  where they were LUS4020 or LUS4018.
- A request whose part waits and that stands under a meeting: accepted
  where it was LUS9004.
- Refused where it was accepted: none expected. The press at a meeting
  asks only comparisons that would be asked at last anyway, before the
  meeting reads a local no comparison could read. A program where
  something after the meeting would fix the unknown otherwise than the
  last step does was LUS9004 before, so it was not accepted either.
