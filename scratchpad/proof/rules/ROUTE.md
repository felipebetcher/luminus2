# The route to persistence for every program

`Persistence.v` states `persistence`, `persistence_exact` and
`waking_order_free` for every program; `Fragment.v` proves them for runs
that keep no check. This is the route for every program, kept whole for
whoever proves it. It uses `Fragment.v`'s `lockstep` where a frame runs
alike from both stores.

## 1. Route

**Induction on the `s` derivation. Both runs are given, and the `t` side
is read off `t`'s own derivation, never re-run.** Fuel and heights are
not needed: each `s` sub-derivation is visited once, by
`run_induction`. The motive quantifies over the `t` side, so no
induction hypothesis is ever applied to a `t` derivation. No run is
ever claimed to exist from a state where it was not run. Three things
rule out the routes that need such runs:
- termination is unknown;
- running a stage>0 frame again changes its path;
- a check is not a function of the store, because its nested checks run
  inline from a larger store and are kept from a smaller one.

That third point is also why the least-fixpoint route through Wakes.v
is not the main line.

The work splits in two by where a fact can be told.

- **Inside a frame the question opens.** Every fact in which `t` differs
  from `s` is outside the frame, so no tell inside can touch it. A frame
  that ends with no wait never had a read of an outside fact wait (L5).
  So from `s` and from `t` the frame's run is the same derivation, step
  for step (L6). This covers all labeling: items, trials and their
  refusals happen only inside frames. The warning about running a
  stage>0 item again therefore never arises.
- **At the question's own level** (mark = `mark s`): the rule, the
  questions asked from it with no frame between, and the checks kept
  and woken there. The obstacle lives here. A check `c` kept by `s` at
  P1 on `g` runs in `t` at P1, and in `s` at P2 when `g` is told. The
  invariant `Ahead X Y` (§2) relates the two runs:
  - `t` is ahead: `facts X ⊑ facts Y`;
  - every check kept in `t` is kept in `s`;
  - each check kept in `t` still waits there (`kept_waits`);
  - each check kept in `s` but gone from `t` carries its `t`-run as
    evidence (`discharged`).

  When `s` finally runs `c` at P2, its run is compared with `t`'s earlier
  run of `c`, against the bound `Y(P2)`. Both start below that bound,
  and both runs exist, so a two-sided alignment (L8) gives:
  - the same outcome;
  - `s`'s new facts are below `Y(P2)`;
  - `s`'s new kept checks are either kept or discharged in `t`.

  A check that `t` keeps but `s` runs cannot happen: `kept_waits` says
  `t`'s read of `g'` waited and `g'` has not moved since, while `s` read
  `g'` from a store below `Y`. Reads are monotone, and a final answer
  never moves.

## 2. Definitions

```coq
Definition same_id (c c' : pending) := (* all fields but `on` *)
  of_question c = of_question c' /\ told_answer c = told_answer c' /\ at_scope c = at_scope c' /\
  at_forces c = at_forces c' /\ at_open c = at_open c' /\ of_uses c = of_uses c' /\ at_place c = at_place c'.

(* c, kept in Y, still waits there: its last run waited on its fact,
   and that fact has not moved since. *)
Definition kept_waits (Y : state) (c : pending) := exists K K1 f,
  on c = Some f /\ improved_facts K Y /\ find (facts K) f = find (facts Y) f /\
  asked (rescope K c) (Ruled (of_question c) (of_uses c)) (Stops (Waits f)) K1.

(* c is gone from Y because Y ran it; what that run kept is kept or gone alike. *)
Inductive discharged (Y : state) : pending -> Prop :=
  | discharged_by K K1 c :
      improved_facts K Y -> improved_facts K1 Y ->
      checked (rescope K c) (of_question c) (of_uses c) (told_answer c) (Gives (Ok 0)) K1 ->
      (forall n, In n (waiting K1) -> ~ In n (waiting K) ->
         (exists n', In n' (waiting Y) /\ same_id n n') \/ discharged Y n) ->
      discharged Y c.

Definition Ahead (Δ : nat -> Prop) (X Y : state) :=
  same_frame X Y /\ improved_facts X Y /\
  (forall f, ~ Δ f -> find (facts Y) f = find (facts X) f \/ (* told alike since *) ...) /\
  (forall c', In c' (waiting Y) -> (exists c, In c (waiting X) /\ same_id c c') /\ kept_waits Y c') /\
  (forall c, In c (waiting X) -> item_stage c = 0 ->
     (exists c', In c' (waiting Y) /\ same_id c c') \/ discharged Y c).
```

`Δ` is a predicate on fact codes: the facts where `t` started apart from
`s`. Frames need `Δ` disjoint from what they can tell (`made_inside`).
The question's own level needs nothing of `Δ`.

## 3. The lemmas

Sizes count lines of Rocq in the style of DCore and DSimulate. "7"
means a mutual induction over all seven relations.

**L0. `run_deterministic`** (7). Two derivations of one judgment have the
same outcome and the same end state. Every pair of rules with the same
conclusion is separated by a premise:
- `staged`;
- `blocked` against `waits_outside`/`next_item`;
- `kept_inside` `Some` against `None`;
- `y <> x` against `join = Some x`;
- `told` `Some` against `None`;
- the stage against 0.

Invert the second derivation in each case. Needed to identify `t`'s
partner judgments, which come out of inversion. **~250.**

**L1. Reads and tells.** Reuse DPersists.v `reading_later` and
`tell_later`. Add:
- `final_agrees`: if `X ⊑ Z` and `Y ⊑ Z`, and `Final f` answers in both,
  the answers are equal (`final_is_kept`, `up_trans`);
- `at_least_up`: `AtLeast` answers in a larger store wherever it
  answered.

**~120.**

**L2. `up_antisym`, `improved_antisym`.** Commutativity gives antisymmetry.
Needed for (W). **~30.**

**L3. Locality.**
- `made_inside_inward`: what is `made_inside` after `framed`, `opened`,
  `rescope` (same mark), or `viewed` is a subset of what was before,
  within one block.
- `made_since_after`: `at_or_after` is transitive along the run's places.
  So `Δ ∩ made_by = ∅` gives `Δ ∩ made_since start = ∅` for every
  question opened inside, and `Δ ∩ made_inside = ∅` in every frame
  opened inside.
- `local_fresh`: a hole made under place `p` is told only by work running
  at or under `p`. Its facts are cut by `undo` when a run that waited is
  dropped, so each run of a check starts with its own holes absent.
  Lean on DUnique's `kept_apart`.

7 for the last one. **~300.**

**L4. `wake_lists`.** `woken`, `committed` and `still_kept` read only the
`on` and place of each check, and `remove_one` goes by place. So a wake
over `Y`'s list visits a sublist (by `same_id`) of what `X`'s visits,
plus the checks `Y` re-kept on `g`. Plain list lemmas. **~150.**

**L5. `settled_waits_inside`** (7). Fix `Δ` disjoint from `made_inside X`.
If `J X p o X1` and some read of a `Δ` fact waits in it, then one of:
- `o` is a `Waits`;
- `o` is a conflict;
- some check in `waiting X1` that is not in `waiting X` waits on a `Δ`
  fact.

The proof walks every rule that drops kept checks:
- `undo` after a refusal goes through `settles`;
- `kept_inside` turns into `Waits`;
- `labels` uses `blocked`;
- `rejoined` sits after `labels`.

It also shows none of these drops a `Δ` check silently: no tell can wake
one. The conflict case is the hole that #5 exposes. Corollary: an
attempt whose `tried` gives `Gives`, or a frame-level refusal, had no
`Δ` read wait. **~400.**

**L6. `frame_alike`** (7, two-sided). Let `X` and `Y` be states with the
same frame and the same kept checks. Suppose they:
- agree on every fact `made_inside` or `made_since` the frame;
- are both below a bound `Z` elsewhere;
- have runs `J X p o X1` and `J Y p o' Y1`, neither of which has a
  read of an outside fact wait (L5).

Then `o' = o`, `waiting Y1 = waiting X1`, and the two runs told the same
facts. Proof: induction on the `X` derivation and invert the `Y` one, as
in DSimulate.v's `simulate`:
- reads that answer in both agree (L1);
- tells touch only inside facts, so they agree;
- the same checks are kept, by L5;
- trials and labels are step for step the same.

This is where all stage>0 work is settled. **~900–1200.**

**L7. `pending_stays`** (7). Over `t`'s run: `kept_waits` holds for every
check kept in the end state, if it held at the start. A check is
(re)kept by `checked_kept`, with the waiting `asked` as its witness. Its
fact can change at its level only through:
- `told`, followed by `woken`, which wakes it;
- `committed`, which wakes the checks whose fact changed.

Inside frames the outer checks are set aside. **~350.**

**L8. `ahead`** (7; the core). For each relation `J`, the motive at the
`s` judgment `J X p o X1` is: for every `Y`, partner `J Y p o' Y1` and
bound `B` such that
- `Ahead Δ X Y`;
- `improved_facts Y1 B`;
- `kept_waits` holds for `B`'s kept checks;
- frame-local facts are fresh in both;

then the following hold:
- **(a)** `o' = o`, or `o'` is a conflict. A `Waits` for `o'` is
  impossible.
- **(b)** `Ahead Δ X1 Y1`.

A second form of the motive is used at a check `s` runs late. There the
partner is the `t` run inside `discharged` (from `K`), and the
conclusion is "**(b')** `improved_facts X1 B`, and every check new in
`X1` is kept in `B` or `discharged B`".

Cases:
- **ask, tell, put, check passing in both:** the induction hypotheses,
  chained.
- **`s` keeps, `t` runs** (`checked_kept` against `checked_now`): record
  `discharged`. `s` gains nothing.
- **`s` keeps, `t` keeps:** same id, maybe a different `on`.
- **`s` runs a check that `t` keeps** (in `wake_some`, or `run_check`
  against `checked_kept`): contradiction. Use `kept_waits` with (a)
  applied to the two runs up to `t`'s waiting read; L1 makes that read
  answer.
- **`s` wakes a check that `t` discharged:** use the second form against
  the `discharged` witness, with `B :=` the current `Y`.
- **attempt:** L6, with `Δ := where X and Y differ`, disjoint from the
  frame (L3).
- **asked with a refusal, and rounds:** `kept_inside` agrees on both
  sides by the same contradiction argument. A check `s` ran inline but
  `t` kept on a fact made inside would have to wait in `s` too, since
  local facts agree.

**~1500–2500.** This is the risk. Write it first for the fragment
`only (fun st => st is SAsk/STell/SCheck)` (DSimulate.only), with no
attempt, put or cycle. That is the pure pool, and it is where the
obstacle lives. Then add `Put`, then `Attempt` through L6, then `rounds`.

**P-mono.** Apply L8 with `X = s`, `Y = t`, `B = t1`.
`waiting s = []` gives `Ahead Δ s t` trivially. (a) gives
`o = Gives r` or a conflict. (b) together with `waiting s1 = []` gives
`waiting t1 = []` and `s1 ⊑ t1`. **~100.**

**P-exact (fixed).** The facts `Δ` belong to other blocks. Block `b`
never tells them, since `made_inside` requires the key. So:
- if `s` answers, L5 shows `s` never waited on `Δ` (a check kept on
  `Δ` cannot be woken, so `waiting s1` would grow, or the outcome would
  be a `Waits`);
- L6 is then the whole proof, run at the top with `Z := t1`, and
  `ends_with_others` is the "told the same facts" clause;
- if `s` conflicts, L5 gives the third alternative, or L6.

**~250.** This one is cheap and should go first.

**(W).** Apply L8's second form both ways between the two orders, with
`B :=` the other order's end. The motive needs `kept_waits` at the start
of the wake, or a stale kept check (#3) breaks it. Check that before
starting: `waking_order_free` as stated quantifies over any `s`. Then
L2 gives equal facts. For the conflict case: the step that conflicts in
one order is a tell or a check. The other order makes it too, from a
store at least as large, or conflicts earlier, by L8(a). **~300.**

Total: about **4.5k–6k lines**, of which L8 is 1.5–2.5k and L6 about 1k.

## 4. Weak points

1. Counterexamples #1–#5 above, checked. The statements need the fixes
   before any proof.
2. **L8's late form for a check that runs inside a question that is
   later refused** (`asked_ruled` with a refusal, which undoes). The
   bound must then be `t`'s state at the end of that question's
   `rounds`, not `t1`. I believe the case analysis closes, because
   `kept_inside` is decided by local facts, which agree. It has not been
   checked against a program. Test this first:
   ```text
   q2 at level 0:  Check c (waits on outside g);  Tell h_local ...;  Ret (Refused 9)
   ```
   with `t` holding `g`.
3. **(W) with stale kept checks.** Is the statement true for any `s`?
   No counterexample is known, but nothing in it rules out a check kept
   before the question being satisfiable in `t` already.
   Two orders that tell the same facts wake the same stale checks, so
   I expect it holds. `kept_waits` at the start may still be needed for
   the proof.
4. **L5's conflict case.** After a conflict, a kept `Δ` check can be
   dropped by `undo` with no trace, so `t` may name another conflict. L5 therefore has three
   alternatives. Every user must treat "conflict" as an exit, never as
   an outcome to match.
5. **`next_item` ties.** `earlier` on two distinct places, one a prefix
   of the other, can tie. Then the order of the waiting list chooses.
   This does not touch P-mono, because labeling is inside frames, where
   both runs have the same list. It would touch any statement that
   permutes `waiting` before `labels`.
