# Unit 42: logs and the trace

Branch `unit/42-logs-and-the-trace`. Rows: a1.20, a1.26, a2.18, a2.19,
a3.28, a5.44 (decision 1.10, Logs and The trace). `language/` already
spells the attribute `log(binder = monoid)` with a `Monoid` of the
prelude; the programs of the rows still spell the older
`log(done, append, front, ...)`, and are rewritten to the text as they
move into `tests/`.

## What unit 42 needs of unit 41, against `origin/main`

On `main`: part A (invariants), part B (the head as a meeting,
`heads.rs`, `Step::Turn`, `where_it_stands`). Not on `main`: fill, the
address, the part and the type arguments as parts, the search behind one
door, unit 62's item, 24g, the split of `loops.rs`. The log rule needs
none of them: the index a log names is a value argument of the token's
type, which is a part at the head already (`heads.rs`, `Part`), and the
taking off below runs in the decision, after the body is walked, not in a
step that reads a part where it stands. So nothing is moved.

## The mechanism

**The monoid.** `Monoid(T)` is a `ghost type` of the prelude with the role
`Monoid`: one record of `unit`, `join` (a `ghost function`) and three laws,
`unit_left`, `unit_right`, `associative`, each a field whose type states
it. `list_monoid()` is `.Nil` and `append` with laws proved by induction
(`append_with_empty_right_is_itself`, `append_is_associative`, the left
unit by `.Reflexivity`). `opposite(monoid)` flips `join` and proves its
laws from the monoid's (`symmetry` of associativity); its lambdas capture
`monoid`, so it takes `capturable: Capturable(T) = _` (`syntax.md`, What
no lambda captures). Checked by hand on this branch: all three are
definitions with every law proved, no `external`.

**The declaration.** `#[log(done = opposite(list_monoid()))]` on `Effects`,
`#[log(items = list_monoid())]` on `ArrayList`. The attribute names a
binder of the former and a value. The elaborator writes the value as a
member of its own with no name, of type
`function (the binders before it) -> Monoid(the binder's type)`, and the
block states the log of the former in `Stated` (`luminus_terms`), the
binder's position and that member. The kernel checks that the member's
type is that function type, with `Monoid` read by `Known::Monoid`, as it
checks the shape of any stated thing; the member's body it checks as any
definition. Nothing reads a log but through `Stated` (`Read::stated`),
so no former is read by its name.

**The taking off** (`luminus_elaborator`, new module `log_entries.rs`).
Given a log (the monoid at the token's arguments), a start `t` and an
index `x` a path reaches: find `e` with a proof of `x == join(t, e)`, or
none. One walk down `x`, a layer at a time:

1. `x` converts with `t`: `e` is `unit`, by the right unit law.
2. `x` is `join(a, b)`, read by matching `x` against `join`'s body over
   two fresh variables (so `append(b, a)` under `opposite`): take `t` off
   `a` giving `e1`; `e` is `b` where `e1` is the unit, else `join(e1, b)`,
   by associativity.
3. `x` is a head (a constructor, a stuck call) with one argument that
   holds `t`: take `t` off it giving `e1`; `e` is `x` with that argument
   `e1`, and `join(t, e)` must convert with `x` with that argument
   `join(t, e1)`. This is `.Prepend(.Put, done)` under `opposite`: one
   step of `append` on the constructor the program wrote, never on `t`.
4. `x` is a `match` stuck on its scrutinee: each branch taken off, `e`
   the `match` of the entries, the proof the `match` of the proofs.
5. Anything else: none, and the caller says LUS2001.

Each step that uses a law writes its proof by the rules of a call over
values (`Check::applied`: the law fields, `symmetry`, `transitivity`,
`congruence`); a step by conversion writes none, and where every step is
by conversion the token needs no cast. The token is cast along the proof
(`casts.rs`), which the kernel checks. It never reduces `join` over `t`,
which the program holds.

**Where it is read.** One function, read at four places:

- **The search, where a type asks the entries** (a5.44, the trace): a
  request whose index at a log binder is `join(t, ?u)` with `?u` open, as
  `Effects(append(_, done))` of a result, is answered by a candidate whose
  index takes `t` off: `?u` is solved to the entries and the candidate cast.
  In the search's comparison of an argument (`tokens/request.rs`).
- **A `match` and the exits of a loop** (a2.18; `meetings.rs`): the
  index at a log binder of a token that crosses is, where the ends
  differ there, `join(t, E)`, `t` the index of the token of that former
  live where the meeting began, `E` a part over the entries each end's
  index gives taken off `t`: kept where every end added the same, else
  opened, or read back over a variable. An end whose index does not take
  `t` off is LUS2001 there. A token no live token of its former stood for
  where the meeting began has no `t`: its index is a part as any other.
- **The head of a loop** (a3.28; `heads.rs`): the part of the index at a
  log binder is made `join(t0, E)` before the walk, `t0` the index at the
  entry and `E` the unknown part, since a log only grows: so each call's
  index is over the head's own, and the call's value of `E` is its index
  taken `t0` off. `E` is then decided as any part (kept: the unit at
  every call; following a written variable; opened).
- **A function where its log's entries are asked** (a1.26): a function
  value whose type's result has known entries where the type asked has a
  result with entries left to find, `F(join(t, _))`, is wrapped in a
  lambda whose body calls it, and its result meets the asked one by the
  search above (`expression.rs`, where a value meets a function type).

## Rows and what each needs

| Row | Program | Needs |
|---|---|---|
| a1.20 | `tests/elaboration/attribute_log.lus` | the attribute read and stated; LUS1015 for a binder that is none, LUS2001 for a value of another type |
| a2.19 | `library/effects.lus` | `Monoid`, `opposite`, `list_monoid` in the prelude; `log` on `Effects` |
| a5.44 | `tests/meetings/trace.lus` | the taking off, in the search |
| a1.26 | `tests/meetings/written_log.lus` | the wrap, then the search |
| a2.18 | `tests/meetings/log.lus` | the log at a `match`, LUS2001 for a path that resets |
| a3.28 | `tests/loops/trace.lus` | the log at a loop's head and exits |

## Parts, each landed alone

1. **The declaration** (a1.20, a2.19): the prelude's `Monoid`,
   `opposite`, `list_monoid`; `Stated` with the log and the kernel's
   check; the attribute; `log` on `Effects` and `ArrayList`. With it, the
   defect met: the checker accepts a lambda that captures a value whose
   type holds a type variable (`opposite` without `Capturable`), and the
   kernel refuses it (LUS7001, `CaptureOfFactNotObjective`).
2. **The trace** (a5.44, a1.26): `log_entries.rs`, the search's answer,
   the wrap. `library/system.lus` then goes past its LUS4018.
3. **The meetings** (a2.18, a3.28): a `match`, the exits, the head; the
   meetings with every pair before it lands.

## Research

- **Anti-unification modulo the laws.** Cerna and Kutsia, "Unital
  anti-unification: type and algorithms" (FSCD 2020), and Alpuente et al.
  on A, C and U: modulo associativity and unit the least general
  generalisations are many, and a search would have to choose. Taken:
  nothing of the search. A log is anchored: the start `t` is known, so
  what is left is one left division in a free monoid, unique, found by a
  walk. Plotkin's rule stays for every other part (`meetings.rs`).
- **Normalising by the laws.** CompCert's traces (`common/Events.v`:
  `E0`, `Eapp`, `E0_left`, `E0_right`, `Eapp_assoc`, and the tactic
  `traceEq` that rewrites by them). The same three laws, and the same idea
  of rewriting a trace to a canonical join. Differs: CompCert rewrites both
  sides blindly with a tactic; here one side is the start `t`, so the walk
  only reassociates where `t` is, and writes a proof term the kernel
  checks, not a tactic run.
- **The monoid as a record of laws.** Lean's Mathlib (`Monoid` a class
  with `mul_assoc`, `one_mul`, `mul_one` as fields; `MulOpposite` for the
  flipped one). Taken: the laws as fields of the trait's record, the
  opposite as a definition. Differs: no hierarchy (no `Semigroup` below),
  since one structure is all a log reads.
- **Append-only histories as ghost state.** Iris's monotone lists
  (`mono_list`, the authoritative "log only grows") and Ley-Wild and
  Nanevski, "Subjective auxiliary state" (POPL 2013), histories as
  monoids. Taken: a log is a history that grows by one operation. Differs:
  here the log is an index of a token and the growth is in its types, so
  no ghost resource and no frame-preserving update; the meeting rule is
  what those systems leave to a written invariant.
- **The head of a loop.** As unit 41: Houdini and Liquid Types, the part
  `E` decided over its candidates. What a log adds is the shape `join(t0,
  _)` fixed before the walk, which is the "one-step widening" known from
  abstract interpretation of sequences (an append-only summary).

Cost: the taking off is O(the layers of `x` above `t`), each a conversion
of the size of the entries the path wrote (step 3) or a law applied
(step 2); a meeting pays it once per end and per log binder that differs.

## Answers to the coordinator

1. **One rule, read at four places.** The rule is one function, the
   taking off, and each place gives it a start: a `match` and the exits
   the index where the meeting began, a type that asks its entries the `t`
   it writes, the head of a loop the index at the entry. What a loop's
   head does that a `match` does not: its paths are over its own index,
   not decided until the body is walked, so it fixes the shape
   `join(t0, E)` before the walk and decides only `E`; a `match`'s ends
   are walked over the index of the scope around, and are taken off once
   the ends are walked. The entry is a path whose entries are the unit.
2. **Every instance is a definition.** `list_monoid`, `opposite` and the
   two declarations are definitions with every law proved in the
   language; checked on this branch before anything was built. No
   `external` is added: `sh model/rows.sh --count` stays 380 externals
   and 49 rows owed (none), before and after.
3. **Two paths that wrote different entries.** Nothing is refused: the
   entries are a part, opened, an erased value each path gives (or the
   `match` of the variable over them), and the index after is
   `F(join(t, E))`. Where every path wrote the same entries, the part is
   kept. `syntax.md`, Where paths meet, Logs, says "with `t` the index
   where the paths began and `entry` an opened part: on each path, what the
   path added to `t`". Two things are not said, and part 3 writes them:
   that the entry is a part as any other, so kept where every path added
   the same (the least general generalisation, as Parts that differ says
   of every part; "opened" alone would lose what every path agrees on);
   and that a token no path began with has no `t`, so its index is a part
   as any other. What is refused is a path whose index does not hold `t`:
   "A path whose index does not hold `t` so is LUS2001", which stands.
4. See Research.
5. **What refuses each new mistake.**
   - A monoid of another type, or laws that do not hold: the kernel, which
     checks the stated log's member against `Monoid` at the binder's type,
     and each law as a field of that record.
   - Entries found wrong (a cast along a proof that is not one): the
     kernel, which checks every cast and every law applied.
   - A log read by a former's name, or two readers of a log: a line of
     `DECIDERS` (`structure.rs`), "the log of a former", answered by
     `log_entries.rs` alone; the role `Monoid` read by `roles!`.
   - A meeting that forgets the log and opens the index whole: the
     programs of the rows, and the rewrite `through-loop` of the test of
     meetings, which carries every token of every program through a loop,
     so the trace of every program with effects meets a head.
   - A program: a path that does not grow the log from `t` (LUS2001), an
     attribute on no former or naming no binder (LUS1015), a value of no
     `Monoid` (LUS2001), entries found where known ones are asked
     (LUS2001, `syntax.md`, A written log where one is found).

## State

- [x] Part 1, the declaration: a1.20 (`tests/elaboration/attribute_log.lus`),
  a2.19 (the log on `Effects`, used by part 2). The monoid is a member of
  its own, written by `expression::lifted_member`, over the former's binders
  before its index (`log_entries.rs`, `declared`); the block states it
  (`Stated::logs`, `TermBuilder::state_log`, bytes at format 6). The kernel
  reads no log and knows no `Monoid`: nothing it accepts rests on one.
- [x] Part 2, the trace (on the branch, to land): a5.44
  (`tests/meetings/trace.lus`), a1.26 (`tests/meetings/written_log.lus`).
  What exists: `log_entries.rs`, `logs_of` (the one reader of a former's
  logs, a line of `DECIDERS`), `taken_off` (the walk of the top of the
  module), `answers` (the search's question at a log); the search's `Fit`
  carries what a log answered (`tokens/request.rs`), the candidate is cast
  along the steps (`tokens/address.rs`, `cast_fit`; `casts::cast_along`),
  and the binder given last in the place of the entries is given them
  where it is asked again (`tokens/mod.rs`, `found_for_last`,
  `answered_last`): comparing `append(d, done)` with the token's index
  cannot fix `d`, since `join` computes on what was added. A name standing
  unapplied passes the lambda's written binders by position and leaves
  its implicit ones to be found, as `values.md` says, and a result asked
  with fields more than the call's, every one of the call's among them,
  is found in the scope where the call is bound (`expression.rs`,
  `given_back`, `tuple_written`). Changes of `language/`: none in part 2.
- [ ] Part 3, the meetings: a2.18, a3.28. Not begun; what is left is below.

## What is left: part 3

Rows a2.18 (`scratchpad/foundation/audit/a2/p2/meet_log.lus`, to rewrite to
`log(done = list_monoid())` or `opposite(...)` and move to
`tests/meetings/log.lus`) and a3.28 (a loop over the `Effects`, a program
to write: a `loop` whose turns each `puts`, its result
`Effects(append(_, done))`). Today an index at a log that differs between
the ends of a `match` is opened whole (`meetings.rs`, `differ`), and so is
one at a loop's head, which loses `done` under it: `library/system.lus`,
`read_into` (about line 470), a `match` whose two ends leave different
traces, says LUS9003 there, and is the program to start from.

**The structure to change first.** An opened part is a path of argument
places (`Vec<u32>`), read by `opened_at`, `part_at`, `replaced`, the
sharing in `decide` and `read_back`, and `heads.rs` keeps its own
(`Part { carried, argument }`). A log's entries are no argument of the
index: they are what is left of it once the start is taken off. So the
part needs a second kind, the entries of the index at a path under a
start, as a type (an enum of the two, not a sentinel step): its value at
an end is `taken_off(start, index there).entry`, and where it is written
back the index is `join(start, part)` (`log_entries::joined`). Every
reader of a path then matches the two kinds, and the compiler says where
one is missing.

**A `match`, the ends of a block, the exits of a loop** (`meetings.rs`).
At `begin`, note each token live of a former that declares a log
(`log_entries::logs_of`), with its index: the start where the paths
began. In `decide`, for each crossing whose type has a log at a place in
`opened`, and a start noted of that former (the one that keeps the most of
the crossing's other arguments, as `kept_most` chooses; two that keep as
much are LUS4023): where every end's index takes the start off, the part
is the entries under that start, else LUS2001 at the end that does not
(`log_entries::not_held`). Entries that are one at every end are kept,
as any part (`language/syntax.md` to say so, below). At `give`, an end
whose steps are not empty casts its token along them
(`casts::cast_along`) before it is given.

**The head of a loop** (`heads.rs`, `loops.rs`, `signature`). Where the
unknown for an argument of a carried token is made, at a log, make it
`join(t0, E)` with `E` the unknown part and `t0` the index at the entry,
so each call's index is over the head's own; the entry's value of `E` is
the unit, each call's its index taken `t0` off (the call's token cast
along the steps where `Step::Turn` is made at the call). `E` is then
decided as any part: kept, following, opened.

**`language/` to change with it**, `syntax.md`, Where paths meet, Logs:
that the entries are a part as any other, kept where every path added the
same (Parts that differ already says so of every part; "an opened part"
alone loses what every path agrees on), and that a token no path began
with has no `t`, so its index is a part as any other.

**Then** the meetings with every pair on the programs of `meetings/` and
`loops/` (a change in how rules meet), and the closing run's program
`library/system.lus` read for what moved.

## Defects met

- The rewrite `called-function` of the test of meetings moved a value of
  a function type into a function it then calls at the top. A value that
  names an action makes that function an action (rule 6 of Rules), and
  its call where nothing runs is LUS4021, where the name alone at the top
  runs nothing: the rewrite did not keep the meaning
  (`meetings/written_log.lus`, `doer: Doer = put`, and the plain
  `doer: Same = put` alike). It now takes no place whose stated type is a
  function type, followed through names (`rewrites.rs`, `function_type`).

- `is_open` (`tokens/request.rs`) read a binder given last inside a former
  or a constructor only, not inside a call that does not reduce, so
  `Effects(append(d, done))` with `d` given last was taken as fixed and
  compared by conversion. It reads through every application now
  (`Check::application`). `given_last_in`, whose doc said it finds what
  `is_open` finds, had the same gap: `is_open` now reads the binders given
  last through it, one walk for both. What refuses it again: that one
  walk, and `tests/meetings/trace.lus`.

- The checker accepted `opposite` written without `Capturable(T)`, whose
  lambdas capture `monoid: Monoid(T)`, and the kernel refused it
  (LUS7001). Cause: a capture kept the length of the count's log where it
  was noted, and coming back to a mark dropped those not shorter than the
  log at the mark; the elaborator empties the log as its statements are
  counted, so a capture made before an attempt held the same length and
  was dropped when the attempt was given up. Fixed in `count.rs`: the mark
  keeps how many captures there were (`CountMark::captures`) and taking it
  back truncates to that; no capture holds a stamp of the log any more.
  What refuses it again: the mark names every field of the count, and this
  one now comes back by its own length; `tests/judgments/capture.lus`
  holds the program.
- `meetings.rs`, at its head, cites "rule 6 of `language/theory.md`,
  Rules" for "the search never reduces the operation"; rule 6 is now "an
  action is not a term". The header is rewritten with the rule in part 2.

## Learned

- No comparison fixes what a type leaves open at a log: `append(d, done)`
  against a token's index computes on what was added, as far as the
  constructors the program wrote go, and is then `done` or a list over it,
  so `d` is never solved by unifying the two. The search gives it the
  entries itself (`found_for_last`); a meeting gives each end's value of
  its part the same way, never by unification.
- A log's monoid is a function of the binders up to and with its index,
  so of one binder at least: a member of type `ghost function () -> M`,
  applied to no arguments by `Check::applied`, gave a value the kernel's
  `weak_head` called `Malformed`. Whether a function type of no binders
  is to be written at all was not looked into.
- The search reads a request's index at a log as `join(t, u)` by asking
  which two of its arguments `join` converts with it, so no form of the
  operation (a member, the lambda of `opposite`) is read by its shape.
