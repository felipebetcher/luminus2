# Unit 44: waits, part one

Branch `unit/44-waits`. Rows: a2.20, a2.24, a3.33, a3.34, a5.32, a5.33,
a5.34 (decision 1.14, rules 1 to 4). The rule is
`language/concurrency.md`, Waits, as it stands. It has the bound on the
turn after a wait, and "counts as owed" is gone.

## The mechanism in a few lines

- A turn that waits is **one more place in the list a join point goes
  down by**, read by the rule the kernel already runs (`termination.rs`,
  `goes_down`). It is a new `Measure::Waits(position)`: the binder at that
  position is the loop's invariant of the role "the signals a loop waits
  on", `Waits(thread, signals)`. A call goes down at that place where its
  argument there is `wait(...)` of that same binder: a new
  `Passed::Waited(position)`, read off the value by `passed` as a piece
  is. A call that passes the binder itself is equal there. So a loop that
  waits states `[Waits(w), …the list or the fuel it goes down by…]`, in
  lexicographic order. A turn that waits goes down at the first place,
  and the places after it are free: its next turn may have any measure.
- **The bound.** The model bounds the next turn by the ceiling, the rank
  of the frame that entered the loop. A loop is a join point with its own
  list. A call it makes of anything outside itself is read against the
  binders of the body that holds that thing (`join.rs`: "a call of an
  outer join point from an inner one is checked against the outer one's
  binders"). The same holds of a member of the cycle of the definition
  around the loop, against that member's parameters and fuel, which the
  loop reads as they were at the entry and cannot write. So the rank of
  every frame the loop makes stays below the frame that entered it,
  whatever the loop's own measure. This is the ceiling. It is already in
  the encoding, and it needs no ghost copy of the caller's measure. The
  counterexample of the model (`waits/counterexample.v`) is refused here
  by the rule as it stands: `f(budget - 1)` inside the loop has to go down
  from `f`'s parameter, a piece of `n` or a fuel below `n`'s. After a wait
  has raised `budget`, `budget - 1` is neither (LUS5001, or LUS5005 with
  a measure). Its program is a test (below).
- **The evidence of a wait** is a token. The atomic load that reads the
  flag of a signal unset gives `Observed(thread, signal)`, used once. The
  function `wait` spends it with `Below(level, owed)`, the membership of
  the signal in the loop's set, and the thread's `Obligations` (borrowed).
  It gives back a `Waits` of the same signals. The elaborator writes
  `wait(...)` at a call of the innermost loop wherever an `Observed` of
  one of its signals is live there. It passes the next turn's fuel from
  the maker at the current values, as at the entry, since a wait leaves
  the measure free. A program writes only the invariant and the load.
- A join point whose list holds a `Waits` place never opens in
  evaluation, as an `unbounded` one does not: its recursion is no
  well-founded one in the logic. The fairness of the run makes it end,
  and no proof can. It is code that runs: no proof reaches it, since an
  `Observed` is made only by an instruction.
- **`unbounded` only while owing nothing.** The join point of an
  `unbounded` loop has a binder of type `Obligations(thread, .Nil)`, an
  invariant the elaborator adds and the search finds. The kernel checks
  that an `Unbounded` statement has one (role row). So the entry and every
  call supply it by typing, and nothing has to remember to look.

## Parts, in the order they land

0. **The note from unit 43.** I checked it on this branch. A top-level
   function with a key binder that calls itself with no list is accepted,
   and so is a local function, reading the key of the function around it,
   that calls itself by a half. The defect as written no longer stands.
   Two things I met instead: a local function with a key binder is
   LUS2018 when it is called, but accepted when it is not called. The text
   (`values.md`, Keys) says nothing of a local function. I will settle
   which one is right and fix it in its own commit.
1. **A: the rule.** The library, the kernel's place, the elaborator's
   wait, and rows a5.32, a5.33, a5.34, a2.20, a3.33, a3.34. The meetings
   with every pair before the landing, in the background.
2. **B: `unbounded` owes nothing** (a2.24). The kernel's rule on an
   `Unbounded` join point, the elaborator's invariant, and LUS5006.
   - `system.lus`: `May(waits)` and `Forever(ms)` become `Obligations` at
     `.Nil` for a wait on the outside world.
   - The programs with `unbounded` take an `Obligations`:
     `tests/loops/may_not_end.lus`, `tests/loops/carried.lus`,
     `examples/flag.lus`.
3. **C: the fair lock.** `mutex.lus`: `lock` becomes a queue lock over
   `.Sequential` cells. Each waiter waits on the signal of the one before
   it, at fixed levels. `try_lock` stands as it is. `arc.lus` and the
   examples follow, and `Blocking` goes with its last user. The program
   of a lock in the rows lands here; a5.33 lands in A with `join` and the
   spin, and C adds the lock.

## The library (A)

In `threads.lus`, each with its kind:

| Declaration | What | Kind |
|---|---|---|
| `Level` | `(first: Natural, second: Natural)`, `LevelLess` the `Lexicographic` of `Less` | definition |
| `Signal` | `type (flag: Pointer(u64), level: ghost Level)` | definition |
| `Below(level, owed)` | the tuple of `LevelLess(level, s.level)` over `owed`, by recursion | definition |
| `Named(signal, signals)` | membership, by recursion | definition |
| `Waits(thread, signals)` | `ghost type`, one constructor; role "the signals a loop waits on" | definition |
| `Obligations(thread, owed: List(Signal))` | a token of its thread, no `NoMask` | external name |
| `Made(signal)` | the signal is made at its flag and level: a fact, copied | external name |
| `Unset(signal)` | the signal is not set, used once; the one who sets it holds it, an invariant keeps it | external name |
| `Observed(thread, signal)` | one wait on the signal, used once | external name |
| `make_signal(flag, access, level, obligations)` | takes the flag's whole `Access` at `0`, gives `signal`, `Made`, `Unset`; the thread owes it | external move |
| `set_signal(signal, made, unset, obligations)` | a `.Sequential` store of 1; the thread owes it no more | external instruction |
| `observe_signal(signal, made)` | a `.Sequential` load; where it reads 0, an `Observed` | external instruction |
| `wait(waits, signal, observed, named, obligations, below)` | the turn that waits, read by the kernel by its role | external move |
| `spawn`, `join` | `run` takes `Obligations(child, .Prepend(end, given))` and gives `Obligations(child, [end])`; the parent's `given` leaves its list. `Thread(R, end)` names the signal its end sets; `join` asks `Below(end.level, owed)` | changed externals |

`SignalState` of the entry is not added: the state of a signal is one
token, `Unset`, and a set signal is no token anyone needs (`Only what was
asked for exists`). `Below` of `invariant.lus` exists under that name, so a
module that imports both writes `threads.Below`.

## Answers

### 1. What is assumed

Definitions, with their laws in the language: `Level`, `LevelLess`,
`Signal`, `Below`, `Named`, `Waits`. `Below` is decided by the arithmetic
where `owed` is a list written out; elsewhere it is a premise passed
along.

External names (no statement to prove, a reading in the model):

- `Obligations`: the owed list of `thread_is t (Thread fs owed)` of
  `waits/logic.v`. The frames `fs` are the ranks the compiler states, not
  a token.
- `Made`: `flag_is lf sg ∗ level_is sg l`.
- `Unset`: `unset sg`.
- `Observed`: `observation t sg`.

Assumed, each with its lemma:

| External | Lemma | Statement |
|---|---|---|
| `make_signal` | `wp_make`, with the cell of the flag put in an invariant of the waits logic | less |
| `set_signal` | `wp_set` over the store, the cell from that invariant | less |
| `observe_signal` | `wp_observe` over the load at `.Sequential` | less |
| `wait` | `wp_wait`; the rank and the ceiling are the compiler's, not premises | less |
| `spawn` | `spawn_spec` and `wp_spawn` | less (stays less) |
| `join` | `join_spec`, and `wp_wait` over a spin that `pthread_join` is trusted to refine | same → less |

Every new row is "less" for one reason. Its lemma is in the logic of
`waits/logic.v`, which has no invariants by level and no masks. The lemmas
of the other rows are in the logic of `threads/soundness.v`. No theorem
yet holds a program that uses both (below, 2). Where the switch builds
here, I prove `make`, `set`, `observe` and `wait` in `waits/` and add
their `Print Assumptions` lines and `statements.txt` lines. Where it does
not build, each new row is "none", with that lemma as what is owed.

The `external` of the visibility of stores is not added. The lock of C is
over `.Sequential` cells, and `wp_observe` at `.Sequential` asks nothing
of visibility (`model/README.md`). Nothing would import it. It comes with
the first lock over `.Acquire`.

Counts of `sh model/rows.sh --count`:

- Before: 379 externals, 49 none.
- After A with the lemmas: 387 externals (4 names, 4 assumed), still 49
  none, and less goes from 12 to 17 (four new, and `join`).
- Without the lemmas: 53 none.
- After C: 386, since `Blocking` goes.

### 2. The risk

What `model/theories/waits/` proves today:

- `no_fair_infinite_run`: the system terminates.
- `rule_as_written_does_not_end`: the rule with no bound does not.
- `machine_no_fair_infinite_run`: the machine of `lang.v`, with the ghost
  state beside it and ghost operations as its steps, has no fair infinite
  run. It needs no visibility.
- `waits_end` and `waits_safe`: a program proved in `waits/logic.v` from
  one thread, ending with no frame, has no fair infinite run.

What is not proved:

- (a) That a run of `lang.v` is a run of `waits/machine.v` with its ghost
  operations taken out, the erasure.
- (b) One logic for both. A program with invariants by level and waits
  (the lock) has its safety in the first logic and its waits in the
  second. `wp_plain` carries only plain code across.
- (c) That each loop the checker accepts has ranks: the compiler's claim.

What stands on the part not proved: every liveness claim (a wait
returns, a loop that waits ends). Safety stands on nothing new. Each
ghost external erases to nothing, or to the one instruction it carries,
whose safety is the lemma of that instruction. I write (a), (b) and (c)
into `language/README.md`, What is guaranteed, Waits, in place of the
"two steps" sentence there now, which predates `bridge.v` and
`adequacy.v`. Liveness is trusted so.

### 3. The measure

It is one more reading of the ranks, not a second mechanism:

- a new `Measure` compared in `goes_down`;
- a new answer of `passed`, as the kernel's `CLAUDE.md` asks of a new way
  to go down.

No ghost value of the caller's measure is kept. The ceiling is the
binders the loop reads around it, as above. What refuses a turn that
raises its measure above the call that entered the loop is the kernel's
rule of a call of a member of the cycle (`stated_termination`), or of an
outer join point (`join_called`), read against the binders of the body
that entered the loop. Each such call must pass a piece of those binders.

Oracle:

- A mutant **`Wait`** writes, at a call that goes down by `Waits`, the
  binder itself in place of `wait(binder, …)`. It must be refused
  (`Recursion`).
- A mutant **`WaitOuter`** moves a `Waited` to a call of an outer join
  point: a wait counts only at its own loop.
- For the ceiling, a mutant **`FreshFuel`** passes, at a call of a member
  of the cycle from a loop, the fuel maker at the measure in place of a
  piece of the caller's fuel. That is exactly the counterexample's step.
  I add it unless an operator of today already writes it; I check that in
  `mutants.rs` first.

The kernel's refusal reasons gain one for a `Waited` that is not of the
innermost join point (`refusals.rs`).

### 4. What a program is told

| Mistake | Code | Sentence | Names |
|---|---|---|---|
| A wait on a signal not below every level owed (out of order), at a turn, a `join` or a lock | LUS3001 | `concurrency.md`, A wait: "`Below(level, owed)`, a hole of Decided arithmetic" | the goal `Below(level, owed)` with `owed` written out, and the call that asked it |
| A wait on a signal the loop does not name | LUS3001 on `Named(signal, signals)` | Waits, A turn that waits, second point | the signal and the loop's set |
| A turn that neither goes down nor waits | LUS5005 | `values.md`, How it ends, 5 | what was tried, and "no signal observed unset at this call" where the loop names signals |
| `unbounded` entered or turned while owing | LUS5006 (new), "an `unbounded` loop is entered while the thread owes signals" | `syntax.md`, May not end | the loop, and the owed list found, or that no `Obligations` is in scope |
| A child that ends owing a signal | LUS2001 at the result of `run` | Waits, Obligations, first point | `Obligations(child, [end])` expected and the list found |
| A child that drops its `Obligations` | LUS4001 | the same point | the token |

Each row of the table is a program of `tests/concurrency/` marked so
(`tests/CLAUDE.md`).

### 5. References

- **Leino, Müller and Smans**, "Deadlock-free channels and locks" (ESOP
  2010). Taken: levels, and a wait only below everything held. Here what
  is held is the signals owed, not the locks, and a lock is one more wait.
- **Jacobs, Bosnacki and Kuiper**, "Modular termination verification of
  single-threaded and multithreaded programs" (TOPLAS 2018). Taken: a call
  ranked below its caller, with ranks from a well-founded order, as call
  permissions. Different: here the ranks are not a ghost bag a program
  moves. They are the lists and fuels the compiler states, and every call
  is read against them.
- **Reinhard and Jacobs**, "Ghost signals" (CAV 2021). Taken: obligations
  to set signals, levels on signals, and a busy wait justified by
  observing an unset signal, one per turn that waits. Different: their
  wait permission is bound to a degree that the waiting thread spends. Here
  the bound is the ceiling of the activation, as `waits/system.v` states
  it, and the compiler keeps it by the nesting of join points.
- **D'Osualdo et al.**, "TaDA Live" (TOPLAS 2021). Its layered
  obligations and environment liveness are read, not taken: the rule
  here has no layers, only levels.
- **Iris later credits; Trillium; Lili.** Not taken. `model/README.md`
  says why a refinement carried by the weakest precondition does not fit
  here: a call takes its rank from an infinite order, and the infinite run
  is built with König's lemma, which needs an axiom.

Before each piece is built, I check its sources again. That check goes
into the top of each module the piece touches.

### 6. What stands on this

- **Unit 45** needs:
  - `Obligations` (A);
  - the `Measure` place in `goes_down`, to add the measure of observable
    events beside it (A);
  - the rule of an `unbounded` join point owing nothing, and LUS5006,
    which a server loop reads the same way (B);
  - `main`'s `Obligations(first, .Nil)` is its own.
- **Unit 46** stands on 45 and needs nothing of A, B or C directly.

## Rows and their programs

All under `tests/concurrency/`:

| Row | Program | Part |
|---|---|---|
| a5.32 | `obligations.lus`: make, set, spawn gives two of three and the child sets them and its end; a child that ends owing (LUS2001) | A |
| a5.33 | `wait_order.lus`: `join` below what is owed; a `join` out of order (LUS3001); a spin out of order (LUS3001) | A |
| a5.34, a3.33, a2.20 | `spin.lus`: a loop with no measure whose every turn waits; a loop that mixes a turn that goes down with one that waits; a turn that does neither (LUS5005) | A |
| a3.34 | `spin.lus`: the set named in the loop's list; a wait on a signal not named (LUS3001) | A |
| (the model) | `raised_measure.lus`: the counterexample, refused | A |
| a2.24 | `unbounded_owing.lus`: `unbounded` with `Obligations(t, .Nil)`, and with one owed (LUS5006) | B |
| (the lock) | `lock.lus`: two threads under the fair lock | C |

## State

- [ ] Part 0: the note of unit 43 does not stand as written (checked);
  a local function with a key binder is LUS2018 only where it is called,
  which is still to settle against `values.md`, Keys.
- [ ] A, built, not landed:
  - kernel: `Descent::Waits`, `Passed::Waited`, `Known::Wait`, and a name
    bound to a wait keeps what it waited on (`bound_to_a_wait`);
  - elaborator: `loops::waits_at_call`, and the calls that wait set apart
    in `measure::ends`;
  - library: `threads.lus` (`Ending` names the end signal in the type of
    a thread's result; `given` of `spawn` is a family over the state);
  - text: `values.md` How it ends 3, `concurrency.md` Waits,
    `README.md` What is guaranteed;
  - oracle: `JoinWaits`;
  - programs, all passing: `tests/concurrency/spin.lus` (a5.34, a3.33,
    a3.34, a2.20), `wait_order.lus` (a5.33), `obligations.lus` (a5.32),
    `raised_measure.lus` (the counterexample).

  Left before it lands:
  - the head defect below;
  - the lemmas of the four externals, whose rows say "none" now;
  - `FreshFuel`, the counterexample's step as a mutant;
  - the meetings with every pair.
- [ ] B
- [ ] C

## Defects met, not fixed yet

The coordinator's order to the landing of part A (after the merge of
`origin/main` at 902a755d, which changed none of these):

1. **The meetings: a `match` behind a name counts a ghost fact as used
   once.** `tests/concurrency/obligations.lus`, `parent`, under
   `rows-behind-name` and its pairs: LUS4001 on
   `threads.spawn(...).made.made`, the `Made(end)` of the `.Ok` side, at
   the end of the `.Error` path. The program as written is accepted, and
   `Made` is `ghost`, so the rewrite's report is the wrong one. The cause
   is in the count of a field of a scrutinee bound to a name, where the
   field is of a side the path does not take; not found yet. Repeat:
   `cargo test -p luminus_cli --test programs -- net=meetings pairs=all
   concurrency/obligations`.
2. **The meetings: `declared-ahead` warns LUS2057 where the program does
   not.** `Given` (`obligations.lus`), a function whose result is a type
   and whose binder holds an `Unset`. The warning comes from the rule of
   a function type: `binders.rs`, `Binders::answer`, obliges `NotCounted`
   wherever the function type states the kind `Erased`
   (`function_type`, `ghost = stated == Some(Kind::Erased)`). A function
   type read from a term states the kind it was found, so the declared
   type of `Given` obliges it, while the definition as written, whose
   type is inferred, does not. Which is right is a question of the text:
   `theory.md`, What a function is, says "In a `ghost function`, a binder
   of a type known to be used once that writes no mark is a warning",
   just after saying a function is erased when written `ghost function`
   or when its result is a type. Read as the written form, the warning
   under `declared-ahead` is wrong, and the rule must know whether the
   kind was written; read as every erased function, the definition as
   written must warn too, from the rule of a function once its kind is
   found. Settle the reading, write it in `theory.md`, and fix the rule
   it makes wrong.
3. **The head opens a token that a call's hole reads.** A loop carries
   `Obligations(thread, owed)` and its turn calls `threads.wait`. The
   value of the part at the call (`heads.rs`, `path`, `part_at` of the
   token that answers there, the `obligations` `wait` gives back) is the
   `owed` binder of `wait`'s call, an unknown not solved when the head
   decides, even with the parts solved to their candidates (`holds` sees
   `_` against `owed`). So the request for `wait`'s `obligations`, whose
   index is that unknown, leaves it open: the search claimed the carried
   token and did not solve the index to the token's part, or the press
   at `path` answered the request without unifying the index. That is
   where to look (`tokens/waiting.rs`, the press; `heads.rs`, `path`).
   Program: `tests/concurrency/spin.lus` with `obligations` taken out of
   each loop's list, as the coordinator asks once it is fixed. Every loop
   of `spin.lus` and `raised_measure.lus` states it now.
4. **The lemmas** of `make_signal`, `set_signal`, `observe_signal` and
   `wait`, as rules of `waits/logic.v` over the flag's cell (the switch
   builds here; `make -j3 theories/waits/assumptions.vo` from `model/`).
   Counts now: 388 externals, 13 less, 54 none (379, 12 and 49 before).
5. **The mutant `FreshFuel`**: at a call of a member of the cycle from
   inside a loop, the fuel maker at the measure in place of a piece of
   the caller's fuel. Give the count of mutants of each operator before
   and after.
6. Land part A with `./land.sh`.

## What I learned that the documents do not say

- On this machine a test of one program takes 30 to 55 seconds, most of it
  the check of the base, and more while the switch of Rocq builds.
- The program writes the wait: `(waited = next) = threads.wait(waits =
  waits, ...)`, and a call that leaves the `Waits` out passes the last one
  of its loop in scope. A call of `wait` takes tokens, so it is no term,
  and the name bound to it keeps no value: the kernel keeps beside the
  name which binder it waited on (`Check::bound_to_a_wait`).
- `Below` and `LevelLess` are propositions, so a hypothesis of the same
  type answers the hole; as `ghost Type` the arithmetic was asked and
  failed.
- `Observed` is given whole on the side where the flag read 0, not in a
  tuple, so both branches of the `match` take the one local.
- The switch of Rocq builds here (`~/.opam`, `opam` in `~/.local/bin`):
  `opam exec --switch=luminus-model -- make -j3 theories/waits/assumptions.vo`
  from `model/`, three minutes.
