# Trials and barriers: one structure

Wave 4, task 0, area A (`switch.md`). The design was shown to the user
and approved, its four questions answered as proposed, and is built: the
model, the engine and the rules follow it, and its programs are in
`luminus_machine/tests/reference/programs/`. Where building changed it,
the change and its reason are in "What building changed", at the end,
and the sections above say what was built.

## What was found, checked at aa43e422

Each claim of the two analyses holds. The line numbers are at aa43e422.

| # | Claim | Where | Shown by |
|---|---|---|---|
| 1 | A trial is kept once its run answers, with work inside still waiting on a read only a barrier answers | `Engine.v:2165` reads no `busy`; step 6 at 2176 does. `stability.rs:378-391` | `trials/waiting_work_met_in_the_trial`: today's model refuses the block, where the trial should be given back |
| 2 | The barrier takes the least choice before it freezes the reads that wait | `Engine.v:2294-2301` | `barriers/value_read_before_choice`: today's model answers 1, where the language gives 2 |
| 3 | The Rust orders two actions of two kinds by the order they were posted | `groups.rs:786-796`, `groups.rs:917-939`, `reduce` at 1034 | Read in the code. `Taught`, `DefaultTerm` and `Defaulted` share `DEFAULT` (stage 7) and take their place from a hole |
| 4 | A trial given up hands its cause to no one, and a trial's `Unanswered` and a stuck group carry no place | `Engine.v:2168` passes `[]`; `refuse_stuck` passes `after_conflicts` alone | `trials/inner_refusal_reaches_the_root`: today's model explains `(stuck ())`, no root and no place |
| 5 | The guard reads "the task is gone" as "accepted" | `checks.rs:97-113` | Read in the code |
| 6 | A refused block is run again to be explained, and 18 blocks spend the rest of the bound there | `switch.md`, H | Not measured again here |
| 7 | Layers 3 and 4 of `EngineStatements.v` are stated, not proved | `EngineStatements.v:360-464` | Read |

One inference of the analyses did not hold. I expected a default that
reads its own open hole settled (`read_at_the_barrier`) to let a later
default decide first. It does not. The later choice's trial is opened
inside the earlier one and takes every task of it, and the reads are
answered by place. So the earlier default decides
(`choices/settled_read_in_choice_before_later_choices`). The cost is the
depth of trials, below.

## The design in short

1. **At a barrier, first the reads no choice can move, then the choice,
   then the rest.** A read of a class that holds a value is answered
   before any choice. A read of an open hole, and a fact read whole,
   wait until no choice is left.
2. **A trial is kept only once its own barrier has nothing to do before
   a choice.** Its reads of a value are answered inside it, so what they
   meet gives the trial back. What waits on a later choice goes to the
   frame, and that choice's trial takes it.
3. **One total order of actions, and one stage for each kind of choice.**
   Two actions are ordered by stage, then place, then structure, and the
   structure starts with the kind. The listing refuses two kinds of
   choice at one stage.
4. **A choice names the hole it is for.** The explanation uses it: a
   stuck read of a hole rests on the cause of a trial given up for that
   hole. A conflict always carries the place of the run or action that
   met it.
5. **The guard runs to rest** and answers accepted, refused, waits or
   faulted.

A rule's writer then writes one thing: the plain comparison.
`read_at_the_barrier` is deleted, and so is `Taught`'s read of its hole
settled.

## 1. The order at a barrier

**Model.** `barrier_step` takes the first that applies:

1. every read at a barrier whose target is a hole: a settled read of a
   hole whose class holds a value, and the head of a class that holds a
   value and no head. Each is frozen, as today (`freeze`);
2. the least choice opens its trial;
3. every other read at a barrier, which is a fact read whole;
4. the least settled read of an open hole answers "not proved";
5. the stuck groups at the least place are refused.

Today the order is 2, then 1 and 3 together, then 4, then 5. The change
is in one definition:

```coq
Definition barrier_step (s : state) g : option state :=
  let reads := flat_map (fun t => if within s (group_of t) g
                                  then match reads_whole s g t with Some e => [e] | None => [] end
                                  else []) (tasks s) in
  match filter (fun e => match snd e with OnHole _ => true | OnFact _ => false end) reads with
  | e :: es => Some (fold_left freeze (e :: es) s)
  | [] =>
  match least (fun a b => choice_before (snd a) (snd b)) (filter (fun e => within s (fst e) g) (choices s)) with
  | Some (c, a) => (* opens the trial, as today *)
  | None => match reads with
            | e :: es => Some (fold_left freeze (e :: es) s)
            | [] => (* "not proved", then the stuck groups, as today *)
            end
  end
  end.
```

**Why step 1 can come first.** The engine decides from what the store
holds; the writer classifies nothing. A read of a class that holds a
value gets an answer that stays true whatever a choice adds. A value told
the class later meets the frozen one by the language's equation, and the
equation refuses where they are not one. This is why a frozen hole never
moves (`frozen_stays`). An open hole is different: a choice may give it
its first value, so "not proved" must wait for every choice. A fact read
whole may be told by a choice too, and a freeze that moved would be the
fault `FedBack`. So steps 3 and 4 stay after the choices.

**The two directions.**
- A read that would tell a choice's hole is answered first, so the
  program's own value wins and the choice finds its hole decided
  (`barriers/value_read_before_choice`).
- A read that needs the hole the choice gives waits for it. A read of the
  head of an open hole is no barrier read at all: it waits until the
  default tells the hole. A settled read of the open hole is answered at
  step 4, after the default (`barriers/sum_reads_its_default`,
  `n = 2 + 3`).

**Compared with the sources.** Each was read in its source on master,
quoted line by line by a sub-agent and not opened again by me.
Schulte's own text on spaces was not reached.
- Lean's `synthesizeSyntheticMVars` (`Elab/SyntheticMVars.lean`,
  lines 639-674 on master). It loops: it resumes postponed work with
  errors postponed, then applies a default, then forces the work with its
  errors, then reports what is stuck, and it starts again after each
  success.
- GHC's `simplifyTopWanteds` (`GHC/Tc/Solver.hs:479-486`). It
  solves first and defaults after. A candidate default is tried by
  solving again every constraint on its variable in a scratch
  implication. It is taken only where nothing is left
  (`tryDefaultGroup`, `Default.hs:1258-1281`).
- Oz's spaces, in Van Roy and Haridi (arXiv cs/0208029, section 7.4)
  and the Mozart 1.4 reference: a space is stable where no binding from
  outside can make it run, and a choice is committed only in a stable
  space.

All three answer what the store already settles before they choose. This
design does the same.

The hypothesis also had Lean's tentative pass: answer every read inside
a trial, keep the answer where the reader goes on, and give it back where
the reader fails. It is not needed here, because the answer of a step-1
read cannot be wrong: a reader that fails on it fails in every later
state too. The reads that could be wrong (an open hole, a fact read
whole) are the ones a reader of "not proved" decides on. In this engine
those decisions are the choices themselves, and the choices come before
those reads. A tentative pass would cost a copy of the frame at every
barrier and would change no ending.

**Rust.** `groups.rs`, `barrier_step`: the same order. It splits
`reads_whole` by its target, which it already knows.

## 2. When a trial is kept

**Model.** One line of `own_step`, and a read named for it:

```coq
Definition reads_a_value (s : state) g (t : task) : bool :=
  match reads_whole s g t with Some (_, OnHole _) => true | _ => false end.
Definition reads_first (s : state) g : bool :=
  existsb (fun t => within s (group_of t) g && reads_a_value s g t) (tasks s).
...
| Some (Answered (Ok v)), Trial a =>
    if (holds_to_end L a && choices_left) || reads_first s g then None else Some (keep s g v)
```

`reads_whole` moves above `own_step`. While `reads_first` holds, the
trial has no step of its own. It is a barrier, so its barrier answers
those reads (step 1). What they meet fails the trial, which is then given
back. So the `Unify` a default's comparison posts is met inside the
trial (`trials/waiting_work_met_in_the_trial`, the case of
`t: u64 = 0`).

**One ending for groups and blocks.** A group whose body has answered is
kept once its barrier has nothing more of its own to do:
- a block or a frame: nothing (today's steps 3 and 6 of the own step);
- a trial: the reads of step 1;
- a trial held to the end: the reads of step 1 and its choices.

The rest belongs to the frame. This is one rule. Each kind of group only
sets how far its own barrier reaches.

**Why not "kept only where nothing in it waits".** I weighed that first.
It makes a trial take every later choice inside itself, and that is wrong
in two ways:
- *It blames the wrong choice.* Say the work of choice A waits on a hole
  only a later choice B tells, and then fails with B's value. B's trial
  is given up inside A's. A's work still waits, so A is stuck and given
  up too, though A did nothing wrong. Then B runs alone. The hole A was
  for is left open, and LUS2002 is said at A. Lean commits a default
  once its own subgoals are solved (`synthesizeUsingDefaultInstance`
  under `commitWhen`, lines 178-213). GHC solves again only the
  constraints on the defaulted variable. Neither waits for unrelated
  work. Here the waiting work goes to the frame, B's trial takes it, and
  B is given up (`trials/waiting_on_a_later_choice_goes_with_it`).
- *It nests trials as deep as the choices left.* A keep then joins each
  layer into the one around it, so the cost grows with the square of the
  depth.

**A trial whose own run is waiting** (not its posted work) still takes
the later choices inside it, as today. The choice cannot be decided
without them. This is what `read_at_the_barrier` causes today for a
default whose hole is open (below, Cost). The design removes that read,
so this case comes back only where a choice's own run truly needs a later
choice, as the table's choice needs a type only a binder's default gives.

**Rust.** `stability.rs`, `own_step`: the census adds, for each trial
whose body has answered, whether a task inside it has a read of step 1.
`barrier_step` computes the same read for each task (`reads_whole`), so
the census reuses it.

## 3. The order of actions and the stages of choices

**What is wrong.** The model asks for a strict total order of actions
(`Engine.v:259`, `strict_total (action_before L)`). The Rust compares two
actions only where they are of one kind (`choice_before`, `run_before`).
Otherwise neither is before the other, and `reduce` keeps whichever came
first in `state.choices`, which is the order they were posted in.

**The order by structure, whole.** Two posed actions are compared by
their kind first, by its position in the listing, and then by their
content. This is the model's order by structure ("variant, then field by
field"), with the listing as the variant. It makes `run_before` total
for actions of stage 0 as well, which all share stage 0. The rule lives
in one place, `Reading::compare_choices`, and both orders call it.

**One stage for each kind of choice.** The position in the listing must
not decide which of two kinds of choice is tried first: nobody reads the
listing as a precedence. So the precedence is the stage, which the
writer writes. The listing is refused when it is built where two kinds
of choice share a stage. That is a check in `Listing`'s builder, run by
every test that builds one, with a test of its own. With this,
`choice_before` (stage, then place, then structure) never compares two
kinds at one stage. A cross-kind tie can no longer be written.

**The ranks.** The language gives most of the order (`syntax.md`, "What
is left out"; `values.md` on literals). Today `DefaultTerm` covers two
rules of the language at one stage: the type of a literal, and a value's
own type where nothing tells it (a tuple's, a block's `Unit`). They split
into two kinds.

| Kind | Stage before | Stage | What the language says |
|---|---|---|---|
| `FromTokens` | 1 | 1 | the first way of finding what is left out |
| `Decide`, with a type's one value as a step of it (2f4a37c5) | 3 | 2 | "at the end of a definition the literals are decided first, then the binders that the table of instances fills" (`values.md`): a literal's hole is decided here |
| `FromTable` | 4 | 3 | |
| `FromFacts` | 5 | 4 | |
| `FromHypothesis` (held to the end) | 6 | 5 | |
| `Taught` | 7 | 6 | silent; before the defaults, by the user |
| `LiteralType` (from `DefaultTerm`: `roles.rs`, `operators.rs`) | 7 | 7 | "a literal that nothing gives a type is a `Natural`" (`values.md`): a default |
| `OwnType` (from `DefaultTerm`: `tuples.rs`, `functions.rs`) | 7 | 8 | silent with respect to `Taught` |
| `Defaulted` | 7 | 9 | "after every other way of finding it" (`syntax.md`) |

Putting the literals first also removes a nesting. Today the table's
choice for `1 < 2` waits on a literal's type that only the last stage
tells, so its trial takes that default inside it.

**Ambiguity.** Across kinds, the ranks are the language's precedence.
Within one kind, the order is by place, then structure, as today. One
rule sees every candidate of one choice, and that rule is where an
ambiguity is said. Lean does this for an overload: one elaborator tries
every candidate, and more than one success is "Ambiguous term"
(`App.lean`, `elabAppAux`, lines 2262-2298). GHC does it for
instances: more than one candidate left after the overlap rules is a
failure (users' guide, "Overlapping instances"). The language
already writes one such rule: "where two that say different things
answer, the call names one" (`syntax.md`, facts). So the engine never
picks between two candidates the language leaves equal; their rule
decides. Two choices of one kind at one place differ only where a kind
takes its place from something shared by several data. `Taught` does:
it takes the place of its hole, where the language says "the first such
equation in the source first". Its place should be its pair's, which is
a change in the rule.

**The order is read only where nothing steps.** `choice_before` is read
only by `barrier_step`. `run_before` is read only for step 4. The order
of names is read only by the opener of a candidate and by the
explanation's one order. Each is read in a settled group. The census
adds `reads_first`, read at a settled trial's own step. Between barriers
nothing reads an order, so propagation may run in any order or in
parallel. Once the order is total, `reduce` no longer reads the order of
`state.choices`.

**Rust.** In `luminus_rules`, a choice kind declares its stage as today,
and `Listing` refuses a second kind at a stage. `Reading` compares two
posed actions by the kind's position and then by content. `groups.rs`
calls it in `choice_before` and `run_before`. The reference language
(`tests/reference/language.rs`) shares stage 1 between `Chosen` and
`Held`. `Held` gets a stage of its own (2), and `Later` takes 3, in
`holes.ml` too. Codes 52 and 53 never meet another code of stage 1 in
any program, so no model moves.

## 4. A choice names its hole, and a conflict its place

**The hole.** Every choice of the elaboration is a way of finding one
hole: `Defaulted` and `FromTable` carry it last, `Decide` and
`FromHypothesis` carry it, and `DefaultTerm` mentions it. `Taught`
carries its `Unify` alone, so it names the first hole of its pair.
`Choice` gets `fn hole(self, world) -> Option<Hole>`. The model's language gets
`choice_hole : action -> option hole`. In the search language it is the
first argument of a choice, where that is a hole, and codes 54 to 57 and
59 stand at that hole's place (`choices/two_kinds_at_one_hole`).

**A given-up trial's cause.** Only while explaining, a choice's trial
failed by a conflict keeps the pair (its hole, its conflict) in its own
group (`failed_by`; the hole is the trial group's `for_hole`, written
when it opens), and hands it to its frame's attempt group when it ends
(`handed_up`); a trial kept hands its list on too (`keep`). This is a
list of its own, `trials_given_up`. It is not `met_here`, so it refuses
nothing: a default given up because its hole
was decided otherwise is a normal event. When the barrier then refuses a
stuck group whose waited holes include a class that holds such a hole,
the stuck conflict rests on that cause (`AfterConflict`), and the cause
joins the explanation. So the cause is a root, and the stuck read is
not. In `traits/instance_errors.lus` `asks`, the error is then the inner
`FromTable`'s refusal, at its place, as LUS2001
(`trials/inner_refusal_reaches_the_root`). A running run keeps nothing
(`running_keeps_none` stands). A trial given up inside an outer trial
that is itself given up leaves with it, because its frame's group goes
too.

**A conflict's place.** The model gives a conflict its places through
its sources. Two conflicts get none today:
- `own_step`'s `Unanswered a` takes `[FromRun (place_of_action L a)]`;
- `refuse_stuck`'s `Stuck` takes `FromRun (opened_at_of s c)` before
  `after_conflicts`.

In the Rust, `met_conflict` takes the place as an argument that cannot
be left out. The engine passes the place of the run or action that met
the conflict. `refusal_of` in `faults.rs` then reads a place in place of
inferring one, wherever the rule's refusal gives none.

**What it does not do: the second run.** The hypothesis was that the
cause kept in the first run would let a refused block go without being
run again. It does not, for this reason. The first run stops at the
block's first conflict, and which conflict comes first follows the
order. The error is the least root over every conflict met, and only the
explaining run meets them, in its one order (`explaining_step`). Running
every block explaining would keep sources for every tell of every block,
the ones that stand among them. That is the memory the run is designed
not to hold ("only what was asked for exists").

The 245×10⁹ instructions are not the cost of running again. The run
reached its conflict within 1,145 to 10,483 steps. They are the cost of
what explaining does past it: the block's work goes on with the conflict
held, and in these 18 blocks it does not end. So the fix for H is
narrower. The verdict is the run's, and the explanation only stops at
the bound. A block whose explanation reaches the bound is said refused,
with "explanation stopped at the bound" and no place, never `bounded`.
No answer then depends on the bound. Whether the explanation should
stop earlier, and how, is H's question (Questions, below).

## 5. The guard of the head key

`check_refused_at_once` steps the equation's task alone. Where the task
is gone, it says "accepted". But the task is also gone after it posted
the equations of the parts, which the guard never steps and which may
refuse. It is gone after a fault too, since a fault drops every task.
That is the panic at `eta.lus` line 60.

The guard runs its copy to rest: it steps every task the copy holds
until none can step, takes no barrier, and answers one of:

```rust
enum AtRest { Accepted, Refused, Waits, Faulted }
```

The answer is read from the state, never from a missing task:
- `Faulted`: the copy holds a fault;
- `Refused`: the group failed;
- `Waits`: a task the equation started is still waiting;
- `Accepted`: none of these.

It panics on `Accepted` alone. It runs only where debug assertions are
on and two keys meet, as today.

## What a rule's writer writes

**`default_required`** (`forms/entries.rs`). Before:

```rust
    read_at_the_barrier(hole, acting, world).await;
    let value = value_at(asked, hole, checker).await?;
    let same = (asked.context(), value, default, Comparison::Same);
    require(checker.converts(asked, same), ()).await;
```

After, the plain comparison of 415d5f8c's parent:

```rust
    let value = value_at(asked, hole, checker).await?;
    let same = (asked.context(), value, default, Comparison::Same);
    require(checker.converts(asked, same), ()).await;
```

The hole decided otherwise gives the trial up, because the `Unify` the
comparison posts reads it inside the trial (section 2). An open hole is
told the default at once.

**`from_table`** (`table.rs`) stays as it is. Its plain form becomes
right: the `require(checker.converts(...))` at its end is met inside the
trial. Its `settled_value` in the `RestsOn` case stays. That read asks
whether anything decided the cell once nothing is left to choose, which
is what step 4 answers.

**`term_required`** (`roles.rs`) drops `read_at_the_barrier` too, and
`read_at_the_barrier` is deleted. **`unified`** (`unify.rs:240-249`)
drops its read of the taught hole settled: the `Taught` trial reads the
hole's value and compares, as a default does.

**A new rule: a type's one value** (backlog E, stage 3). It decides a
hole whose type has one value as that value. Written today, it would
need `read_at_the_barrier` before its comparison, or a hole whose type
was told `Unit` through a value with no head would refuse the block. In
the new design it is written plainly. The names of what is not
written yet (`OneValue`, `one_values`, `only_value`) stand for the
rule's own parts:

```rust
/// The hole of `action` is the one value of its type, where its type
/// has one (`proofs.md`, Decided holes).
#[waits]
pub(crate) fn one_value<'w, 'b>(
    action: OneValue,
    _: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    let (scope, hole, type_) = world.one_values.get(action.0).parts();
    let asked = checker.asked_at(scope, hole);
    let type_ = value_at(checker.asked_at(scope, type_), type_, checker).await?;
    let Some(only) = only_value(asked, type_, checker).await? else {
        return Ok(());
    };
    let value = value_at(asked, hole, checker).await?;
    require(checker.converts(asked, (asked.context(), value, only, Comparison::Same)), ()).await;
    Ok(())
}
```

The writer does not need to know when the trial is kept, or the order
in which the engine steps. A comparison met in the trial gives it up. A
type that only a later choice tells makes the trial wait for that choice
(section 2).

## What can no longer be written

| What | What stops it |
|---|---|
| A trial kept while its own barrier still has a read of a value to answer | The own step (`reads_first`), in the model and the census |
| A choice taken before a read the store already settles | The barrier's order |
| Two kinds of choice at one stage | The listing, refused when it is built |
| An order of two actions that reads the order they were posted in | The order by structure, starting with the kind |
| A conflict with no place | The engine's `met_conflict` takes the place as an argument |
| "Gone" read as "accepted" by the guard | `AtRest`, read from the state |
| A rule that reads its own hole settled to know whether it was decided | Not forbidden. It is no longer needed, and the comments of `settled_value` say what it costs (nesting) |

## Cost

**In the model, measured.** I made both engine changes (sections 1 and 2)
on a copy of `Engine.v` in `/tmp` and ran the whole search. That was 224
named programs, the 7 new ones among them, and 200 drawn. The model of
every program that ends as marked in both runs is byte for byte the
same, counts included. Three programs differ:

| Program | Today | With the change |
|---|---|---|
| `barriers/value_read_before_choice` (new) | answer 1, 36 states | answer 2, 28 states, 3 barriers |
| `trials/waiting_work_met_in_the_trial` (new) | refused, 20 states | answer 4, 20 states, 2 barriers |
| `choices/default_settles_over_propagation` | answer 1, 30 states | answer 2, 30 states |

The checks:
- every statement the search checks held, 55 in the set, including
  `frame_untouched`, `alike_steps_alike`, `barrier_stays`,
  `decision_reads_kept`, `roots_order_free` and `waits_on_is_enough`;
- every program reached one end in every order (56,917 pairs checked for
  local confluence);
- one tally outside the set broke, "a group's own step still ready", in
  `makers/two_attempts_and_frame_make_hole`. It breaks the same way in
  today's model.

The changes of sections 3 and 4 were not tried in the model.

**In the Rust, measured at the end** (the base b4800aad with the measure
of 7fbdad6a, against the branch's head, the library checked once in the
engine's order, `LUMINUS_MEASURE`):

| | Base | After |
|---|---|---|
| the library's check, the process | 660.7×10⁹ instructions | 1,672×10⁹ |
| the engine's runs | 636.8×10⁹ instructions, 5.98M steps | 1,636×10⁹, 6.68M steps |
| trials opened | 30,270, mean depth 17.6, deepest 143 | 97,250, mean depth 25.3, deepest 107 |
| blocks that stand | 580 | 644 |
| the 1,127 blocks that end in both | 201.7×10⁹, 2.81M steps, 14,379 trials at mean depth 10.6 | 206.9×10⁹, 3.19M steps, 17,404 trials at mean depth 8.2 |
| the 33 blocks that reach the bound in either | 435.0×10⁹, 3.17M steps | 1,428.5×10⁹, 3.48M steps |

Where the blocks end in both, the cost is the base's (+2.6%, with 13%
more steps where more of them get further) and trials are shallower. The
rise is the 33 bounded blocks. Some were refused at once at the base by
an instance whose type failed. Now that the instance stands they reach a
search the base never reached: `FromHypothesis` trials, held to the end,
nest up to 31 deep and retry their candidates by halves
(`offset_into_range_meets_later_start`: 18,190 trials). Others run their
explanation to the bound at about ten times the instructions a step,
since an explaining decision reads a census of the block. These are
findings of A and H in `switch.md`.

**In the Rust, predicted before the build:**
- *Steps.* The barrier takes the same decisions in another order. A
  trial that today is kept with reads of a value pending takes one more
  freeze inside itself. Those reads are not frozen at the frame
  afterwards, so freezes move rather than add. They add only where one
  freeze at the frame would have served several trials.
- *The census.* It reads, for each task inside a trial whose body has
  answered, whether its read is of step 1. That is one class summary,
  which `barrier_step` already reads for the same tasks.
- *Depth of trials.* Today a default whose hole is open reads it settled
  first, so its trial takes every later choice of its frame inside it.
  With k such defaults pending at one barrier, the trials are k deep
  (the new program shows two). Every read inside walks a chain of k
  layers, and the keeps join k layers outward. With the plain
  comparison, each default's trial is one deep. Every literal's
  `DefaultTerm` reads so today. The count to take: the depth of trials
  at each choice, over the library, before and after.
- *Space.* A trial's copy set aside is held until the keep, at most one
  more barrier.
- *Explaining.* One pair (hole, conflict) for each trial given up.
- *Ordering.* One comparison of kind positions per pair of actions,
  only at a barrier.

## What `EngineStatements.v` must restate, and what the search checks

- Layer 2: two new statements.
  - `reads_of_a_value_first`: a barrier opens a trial only where no task
    inside it reads a class that holds a value
    (`barrier_step s g = Some (open_trial …) -> reads_first s g = false`).
  - `choices_one_stage_one_kind`: a law of the language that the Rust
    keeps by its listing. In the model it is a premise of nothing,
    because `action_before` is total already.

  `decision_reads_the_stable_state` and `decision_waits_for_no_one` read
  `barrier_step` and stand as written. The search checks them on the new
  order: `barrier_stays` and `decision_reads_kept` held in the
  experiment.
- Layer 3:
  - `trial_given_back_or_kept` stands as written.
  - New, `trial_kept_after_its_reads`: a step that keeps a trial is
    taken only where `reads_first` is false.
  - New, `trial_failure_is_its_own`: a conflict met by work that ran
    inside a trial, and that waits on no later choice, fails that trial
    and not its frame. This is the statement whose absence let
    `t: u64 = 0` through. It needs `reads_first` and the barrier's order
    together.
  - `holds_to_end_kept_last` stands as written.
- Layer 4:
  - `roots_order_free` and `error_order_free` are restated over the
    explanation with `given_up`.
  - New, `stuck_rests_on_given_up`: a stuck conflict whose waited holes
    meet the hole of a choice given up rests on its cause.
  - New, `conflicts_placed`: every conflict the explanation keeps has a
    place among its sources.
  - `explanation_is_the_run` and `running_sources_none` stand as
    written.
- The search runs every program in every order with these as checks
  (`checks_barrier.ml` for layers 2 and 3, `checks_answers.ml` for layer
  4). The new programs' models are generated by `MODEL=1 holes.sh`. Each
  model that moves is read against the language, as above.

None of layers 3 and 4 becomes proved by this design.

## The programs

In `luminus_machine/tests/reference/programs/`. Each ends as its mark
says in every order, in the model and in the engine. "Before" is the
model at aa43e422, run on them.

| Program | Mark | Before | What it holds |
|---|---|---|---|
| `barriers/value_read_before_choice` | answer 2 | answer 1 | a read that tells a default's hole is answered before the default (claim 2) |
| `barriers/sum_reads_its_default` | answer 3 | answer 3 | `n = 2 + 3`: the head read and the settled read of the type wait for the default, which the reorder must keep |
| `trials/waiting_work_met_in_the_trial` | answer 4 | refused | `t: u64 = 0`: work a trial posted, waiting on a read of a value, is met in the trial (claim 1) |
| `trials/waiting_on_a_later_choice_goes_with_it` | refused | refused | work that waits on a later choice goes with it; the explanation's root is to be 60's refusal through 51's hole, where today it is `(stuck ())` |
| `trials/inner_refusal_reaches_the_root` | refused | refused, `(stuck ())` | `asks`: the inner choice's refusal is the root, at its place (claim 4) |
| `choices/two_kinds_at_one_hole` | answer 3 | answer 3 | two kinds of choice at one hole, the later kind posted first: the stage alone orders them (claim 3; needs codes 54 and 59 at their hole's place) |
| `choices/settled_read_in_choice_before_later_choices` | answer 3 | answer 3 | a choice's settled read of its open hole waits for every later choice, nested, and the earlier still decides: the behaviour the design keeps and the rules stop using |

The mark of a reference program says only how block 0 ends. The two
roots wanted are in the comments. Their models will carry them as
`(explanation 0 ...)` and `(error 0 ...)` lines, and those lines are
read when they are generated. A mark for a root (`;~ ROOT …`) would make
them checked. It would need the README and both readers changed (one
more question below).

## Risks, and what is expected to move

**The reference.** `choices/default_settles_over_propagation` goes from
1 to 2. Propagation told `?a = next(3)`, and the block's read of `?a`
now comes before the default. This is the language's reading: a default
applies "where nothing else fixes the binder". Its comment and the
reference README's line on it change with it.

**Tests and library expected to pass or move:**
- `literals/numbers.lus` and every `x: T = literal`: the comparison is
  met in the trial without `read_at_the_barrier`. They stand as today.
- `traits/instance_errors.lus` `asks`: LUS2001 at the inner call
  (claim 4).
- `eta.lus` line 60: no panic. The verdict is what the language says,
  LUS2001 for two values of `Chain` (B).
- The wait B wants on a variable's reference (a read of its binder's
  decided type) can land. `congruence_with`, `part_of_valid_is_valid`
  and `update` refused with it in the engine's order alone. The likely
  cause was the order of two kinds of choice at `DEFAULT`, or the early
  default, and both go. Not shown until then.
- Literals before the table: a `<` at literal operands where nothing
  runs finds its instance without a nested trial.

**Risks:**
- A read of a class with a value and no head now sees that value before
  a default that would give the class a head. A rule that branches on
  "has a head" (the unifier's `Waits`) takes the other branch there.
  `default_settles_over_propagation` is that case in small. The
  library's blocks that stand are the measure.
- Literal types before the table and before every other way: the
  language says so for the table. Where a binder's default gives a
  literal's type (`T = u8` and a literal of type `T`), the literal now
  decides first, `Natural`, and the default is given up. Per `values.md`
  that is right, but it may move programs.
- A choice's run that waits on a later choice still nests, and a later
  choice it nests that is given up leaves it stuck. That is as today, on
  fewer trials.
- A given-up cause on a hole that is stuck for another reason becomes a
  root that is not the cause. A stuck read is matched only to causes
  recorded for its own class, which keeps this narrow.

## Later: choices side by side

The design keeps this open. The order is total, and each choice names
its hole, so "every choice that touches no hole of a lesser one" can be
stated. What it needs that the design does not give is a trial that
takes less than its whole frame. Today a trial takes everything inside
its frame, so two trials in one frame cannot be side by side. That is
the change to weigh then.

## Settled with the user

1. `Taught` comes before `OwnType`.
2. Literal types come first of all, as `values.md` says. Building showed
   it wrong for `constants/pattern_of_key`; they are the first of the
   defaults ("What building changed").
3. A block refused whose explanation reaches the bound is said
   "refused, explanation stopped" (`Ending::Unexplained`), never
   `bounded`; whether the explanation should stop earlier is H's.
4. The reference programs take `;~ ROOT` marks, checked by the search
   and by the engine's reference test.

## What building changed

- **Literal types are the first of the defaults, not first of all, and a
  term default still reads its type settled first.** The user approved
  literal types first of all, from `values.md`'s "the literals are
  decided first". Built so, `constants/pattern_of_key` (`name_of_key`)
  reported LUS2001 where it passed: the literal `0` in a branch of a
  `match` on a key takes its type, `u64`, only from a read the barrier
  answers after every choice, and `Natural` was told first. Placed after
  `Decide`, after the table and after `Taught`, it still failed; with the
  settled read it passes. So the read is needed, though no longer to
  keep the comparison inside the trial: a type nothing gave is read
  settled first, which waits for every later choice and for the reads of
  open holes before it, and only then is the default compared. That is
  what "nothing gives a type" asks. "The literals are decided first"
  reads as the decision of a literal's hole (`Decide`, now stage 2,
  before the table), and the `Natural` default as a default. Which read
  tells `u64` there is not traced. `default_required` compares plainly:
  no program in the count needed its read back.

- **A failed trial keeps its cause itself.** The design wrote the cause
  straight into the frame. The proofs read `met_conflict` as one edit of
  one group (`met_conflict_reads_groups`, `met_conflict_edit` and their
  users), and the language as no argument of it. So the trial's own
  group keeps the cause (`failed_by`), its hole is a field of the group
  written when the trial opens (`for_hole`, from `choice_hole`), and the
  own step that ends a failed trial hands the causes to its frame
  (`handed_up`). The engine does the same (`Store::met_conflict`,
  `Engine::handed_up`). `group_keeps_none` reads `met_here` alone: a
  running run keeps no cause by construction, and no proof needs it said.
- **The two new fields of a group** are items of the fixed point
  (`IGivenUp`, `IForHole`, `fixpoint/Information.v`); the proofs over
  items, `group_grown`, `keep`, `own_step` and `barrier_step` are
  repaired, and `scratchpad/proof/check.sh` builds.
- **The statements.** `reads_of_a_value_first` (layer 2),
  `trial_kept_after_its_reads` (layer 3) and `conflicts_placed` (layer 4)
  are stated and checked by the search; each holds wherever it reaches.
  `trial_failure_is_its_own` and `stuck_rests_on_given_up` are not
  stated: the first needs whole runs, and the `ROOT` marks of `trials/`
  check the second program by program.
- **`Taught`'s read of its hole stays, and so does the term defaults'.** It is not the pattern
  `read_at_the_barrier` was: it decides by the hole's value whether the
  pair solves it or is read through, and since 641c1e2f whether it is
  refused or pruned, which `elaboration/calls`, `inductive/indices`,
  `inductive/index_problems` and `termination/self_left_out` need. With
  the new barrier a hole with a value is answered in the trial before it
  is kept, so the comparison that follows is met there. An open hole's
  read still waits for every later choice, nested: the cost section says
  what that costs. `read_at_the_barrier` is deleted; `default_required`
  compares plainly, and the term defaults read their type as above.
- **Two costs the change exposed, fixed in the engine.** A census sized
  its reads by every group the block had ever opened, so in a run that
  opens many trials each census cost all of them; it now reads the groups
  that are, through a map (2,651 to 1,699×10⁹ instructions over the
  library, measured). A group's freezes are found by their target, and
  the check of faults reads the frozen facts alone.
- **`choices/two_defaults_both_given_up`** explains with the two clashes
  its defaults met, where it said `(stuck ())`: both defaults are given
  up for the hole the block then waits on, so the stuck read rests on
  them. Every other model moved only by a stuck group or an `unanswered`
  gaining its place (`(stuck (-))`, a run of no place in the search's
  language).

## A trial opens where a choice's run first writes

Landed after the structure above (`fix/trial-backjumping`), model, proofs,
search and engine together.

**What was found.** At c2d599b5 the library's check took 1,674×10⁹
instructions. 1,338×10⁹ of them were 23 blocks that reached the step
bound: 6 whose run did not end, 17 whose explanation did not. Traced
trial by trial, every one had one cause: a choice's trial was opened
before its run wrote anything. The run read, and waited at its first
read; its trial took every later choice inside it; and a later failure
gave it back and ran the later choices again.
- `offset_into_range_meets_later_start`, `exact_windows_join`: ten
  `FromTable` trials whose runs wait nest one in another, with 34
  hypotheses and 9 literal defaults inside. The innermost is refused as
  stuck and given back, then the next, whose copy holds the inner one as
  a choice again: subsets, 210 refusals of about 575 steps.
- `same_children_give_same_subtree`: hypotheses at one place whose runs
  wait at their first read nest eight deep, and are re-explored the same
  way: 2⁸ reopenings at that place.
- `drop_of_take_is_take_of_drop`, `agreed_join_is_associative`: twelve
  hypothesis trials that took no candidate are held to the end; a
  `Taught` run found no answer, and its conflict failed the innermost,
  which told nothing: 2¹² subsets.

**What the sources do.** Read in their text: Ginsberg, "Dynamic
backtracking" (JAIR 1, 1993, sections 3, 4 and 7.2.1); Chen and van
Beek, "Conflict-directed backjumping revisited" (JAIR 14, 2001, section
2), which restates Prosser's CBJ (1993; his paper is a scan, not read);
Marques-Silva and Sakallah, GRASP (CSE-TR-292-96, sections 2.3 and 3).
All three return a failure to the latest choice among those it rests on:
a variable's conflict set (CBJ), its eliminating explanations
(Ginsberg), the deepest decision level among the conflict clause's
assignments (GRASP). Each needs, for every assignment, what it rests on:
a conflict set per variable, `o(i²v)` explanations, an implication
graph. Ginsberg (7.2.1) shows that returning to any culprit but the
latest of the set can lose completeness. Codognet and Sola's WAM
backtracking for CLP and Bruynooghe and Pereira were found only through
citations, not read.

**The design.** A trial is a level of the search, and a level is a
choice that wrote. A choice that wrote nothing is in no failure's
conflict set, whatever the failure read, so it opens no level:
- a choice's run starts in the group the choice was posted in, reads and
  waits there (`ChoiceOf`, `Frame::Choice`), and its trial opens at its
  first write, in the order of choices (`ready_choice`, `barrier_step`).
  A write is anything but a read, a return and a question asked as a
  call;
- a run that answers having written nothing is taken with nothing to
  keep; its refusal is met where it was posted, as its trial's was met
  around the trial;
- a run that waits for ever is given up where its trial was refused as
  stuck, with nothing to give back;
- a trial held to the end holds only where it wrote (`wrote`).

It needs no record of what a write rests on, so the run keeps none
("only what was asked for exists"). Every order ends alike: in the
model the search checks every program in every order, with the 55
statements of the set, and the proofs build.

**What moved.** In the reference, only counts: every ending, explanation
and root is the same. `trials/held_trial_that_wrote_nothing` explained
with its one root twice, met again after the held trial was given back;
it lists it once. In the net `core`, `tokens/meetings` has a block whose
explanation now ends, with the same verdict and codes.

**The cost, at c2d599b5 and after** (`LUMINUS_MEASURE`, the library
checked once in the engine's order):

| | Before | After |
|---|---|---|
| the library's check, the process | 1,674×10⁹ instructions | 244×10⁹ |
| the engine's runs | 1,629×10⁹, 6.68M steps | 200×10⁹, 3.48M steps |
| trials opened | 97,245, mean depth 25.0, deepest 107 | 3,181, mean depth 1.6, deepest 27 |
| the 1,137 blocks that end in both | 291×10⁹, 3.66M steps | 156×10⁹, 3.06M steps |
| the 23 blocks at the bound in either | 1,338×10⁹ | 44×10⁹ |
| an explaining step against a running one | 277,000 against 194,000 instructions | 78,000 against 39,000 |

An explaining step cost about ten times a running one because each
decision's census read every group of deep nests; with shallow trials it
costs about twice.

**What still searches.** One block reaches the bound:
`same_children_give_same_subtree`. Three hypotheses held to the end, at
holes 306, 309 and 312, have about ten candidates each, each a check of
about 300 steps, and every candidate of a later hole is tried again for
each of an earlier one (89, 98 and 212 trials). The run ends refused at
119,357 steps, in 22.7×10⁹ instructions; the explanation reaches the
bound. This is the search the language asks for ("where a later
proposition of the definition is then left with no answer, the next is
tried"), unless the later failure rests on nothing the earlier candidate
told. Knowing that is a conflict set per write, which the run does not
keep (A's backlog in `switch.md`).

## The literal's type and the settled reads, traced

**What tells `u64` in `constants/pattern_of_key`.** In `name_of_key`
the literal `0` of `match other { .Zero { 0 } … }` gets the type the
function gives, `u64`. The pair `type(0) = M` is read under the branch's
refinement, which the literal's type hole does not see, so `solve`
(`rename.rs`) returns `Unification::Taught`: a choice of stage 6 decides
it. `Taught`'s run reads its hole settled (`unify.rs`, `unified`); for an
open hole that read is answered after every choice. So the program's own
`u64` arrives after every default. A literal's default of an earlier
stage, or one that compares plainly, tells `Natural` first: LUS2001. The
term default's settled read exists only to come after `Taught`'s.

**Literal types first of all** (stage 1) cannot hold while that pair goes
through `Taught`: traced with the default at stage 1, `Taught` solves
hole 23 after it. They can once `solve` takes a pair read under a
refinement the hole lacks as solved where its value holds at the hole's
own refinements (`u64` does: it reads no variable the branch refined).
That is C's unifier, `syntax.md`: "an unknown of a value in the program
is solved only by what holds where it stands". `values.md`'s order,
"the literals are decided first, then the binders that the table of
instances fills", already holds where the table reads the literal's
type: a choice's run that reads before it writes waits, and opens its
trial only once the literal's type is told, whatever their stages.

**The three settled reads.**
- `decided.rs`, `not_proved`: the language's meaning, LUS3001 "where
  nothing else decides the hole". The table, a fact and a hypothesis come
  after `Decide`, so the answer waits for every choice. Kept.
- `Taught` (`unify.rs`): its meaning is to read through a hole that
  holds a value, compared under the refinement, and to solve one that
  holds none. Without it 114 library blocks fall (532 of 646 stand) and
  `elaboration/calls`, `inductive/indices`, `inductive/index_problems`,
  `termination/self_left_out` fail. Its timing is not its meaning: the
  read of an open hole waits for every choice, so `Taught`, of stage 6,
  decides after the binder defaults of stage 9, against the order settled
  with the user.
- The term defaults (`roles.rs`, `term_is_default`): a way around: it
  orders the default after `Taught`'s read. Kept until `Taught` decides
  at its stage.

**What the engine lacks.** The rules ask two questions with one read:
"did a choice before mine decide this hole?" (`Taught`; `table.rs`'s
"unless a way before the table found the binder") and "did anything
decide it?" (`not_proved`). Tried: a choice's settled read of an open
hole answered "not proved" once every choice before it in the order is
taken (E3). Then the term defaults compare plainly, `pattern_of_key` and
`Taught`'s four programs pass, and 646 blocks stand; five programs move,
four to "an instance whose type failed" (`equality/quotients`,
`quotients_errors`, `quotients_waiting`, `inductive/default_of_a_parameter`)
and `tokens/facts` no longer reports its marked LUS4020: each rests on a
binder only a later way found, as `table.rs` says it should. Not landed:
applied to every choice it would answer `not_proved` before the table and
the hypotheses, and applied only to a run that has written nothing it
would make a read's meaning depend on whether the run wrote. The two
questions need two forms: the read at the choice's place for a choice,
and the judgment at the end posted as an action of its own, or two verbs.
`decided.rs` and the table's "rests on" (`causes.md`, cause 3) are other
tasks' files; the user decides.
