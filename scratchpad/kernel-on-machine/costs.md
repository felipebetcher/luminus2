# Where the elaborator's core spends its steps and bytes

This counts where the core of `origin/explore/engine-rust` (40bcc17d)
spends its instructions and bytes. For each of the six problems the
brief names, it says what the fastest correct elaborators do. Then it
ranks the changes that would close the gap, each tied to a count of
ours. Both designs on the table (one order per block; barriers that
keep the promise) run on the structures counted here, and each change
says whether it depends on the choice.

## How it was counted

- **The build.** One build of the net `measure`
  (`cargo test -p luminus_cli --test programs`, the one profile), with
  `costs.patch` applied. The patch adds a profile kept per thread
  (`luminus_structures::profile`). It counts instructions by section,
  read with `thread_selfcounts`, and gives each section the
  instructions of its own body, the sections inside it taken out. It
  also keeps plain counts: values interned, memo hits, the bytes of
  frames copied at each pause, the bytes of regions kept, the plans of
  each step, and the census's groups and tasks. Each run of the core
  writes them to `LUMINUS_PROFILE`, and `LUMINUS_PROFILE.live` is
  written as the run goes, for a run killed at the cap. Two switches
  are the experiments below: `LUMINUS_NO_NETS` and
  `LUMINUS_ORDER_INLINE`.
- **The calibration.** An empty section costs 1,824 instructions inside
  itself and 2,008 in its parent. Every count below is corrected for
  that. Before the correction, the profile was about 38,000
  instructions per step.
- **The runs.** One program or one folder to a process, a minute each,
  under the cap of 4 GB, on one thread. Every block is in the engine's
  order.
- **The samples.**
  - `equality/deep_rows.lus` (the block `differ`).
  - `literals/floats.lus`.
  - `library/rounding.lus`, through a program that imports it.
  - The library's first 135 blocks (the prelude).
  - Twelve test folders: `elaboration`, `matching`, `arithmetic`,
    `inductive`, `propositions`, `traits`, `operators`, `judgments`,
    `termination`, `computation`, `levels` and `usage`. Each ran until
    its minute ended.
  - In all, 2,468 blocks, 2,171,768 steps and 7.28 × 10¹² instructions
    in the core.

## The gap

### What a step costs, and what grows

On `elaboration/` (472 blocks, whole, 202,997 steps), instructions per
step:

| Where | With the debug nets | Without (`LUMINUS_NO_NETS`) |
|---|---|---|
| Debug nets (`well_formed`, `fault_now`'s whole check, the pause trials) | 415,361 | 0 |
| Census of the block (`stability.rs`) | 23,477 | 23,470 |
| Cycle walks at each step's end (`step_ends`) | 21,681 | 21,676 |
| Rest of the engine (plan, apply, tell, wake, faults) | 19,647 | 19,644 |
| **The rules** (typing, conversion, unification, forms) | **12,840** | **12,737** |

- The core of the 472 blocks takes 106.5 × 10⁹ instructions with the
  nets and 20.6 × 10⁹ without. Of the run without the nets, the
  counters' own cost is 6.2 × 10⁹, so the core itself is about
  14.4 × 10⁹.
- The whole process, with today's elaborator and the checker's
  admission, takes 146.0 × 10⁹ with the nets and 59.8 × 10⁹ without.
- So the engine costs five times the rules it runs, before the nets.

Per step, by the block's size, over all samples (instructions per step):

| Block's steps ≥ | Blocks | Debug nets | Census | Cycle walks | Rules |
|---|---|---|---|---|---|
| 128 | 599 | 52,079 | 7,826 | 10,342 | 14,379 |
| 512 | 556 | 288,873 | 26,730 | 25,079 | 43,559 |
| 2,048 | 57 | 1,221,948 | 70,760 | 42,771 | 42,789 |
| 4,096 | 8 | 1,862,414 | 93,288 | 51,069 | 14,886 |
| 131,072 (the bound) | 6 | 7,457,583 | 291,869 | 59,023 | 16,107 |

- A rule's step costs the same in a block of any size.
- The nets, the census and the cycle walks each cost more per step as
  the block grows. So a block costs the square of its size. This is
  "the cost follows what is around it", in three places.

**Over all samples**, the debug nets take 92.1% of the core's
instructions, the census 3.8%, the cycle walks 1.1%, the rest of the
engine 1.0%, and the rules 0.8%.

### What the steps are

1,993,675 steps of tasks, by what each did:

| Plan | Steps | Share |
|---|---|---|
| Return (a question's answer handed back) | 702,945 | 35.3% |
| Ask (a question's rule started) | 477,471 | 23.9% |
| Head (a hole's head read) | 298,769 | 15.0% |
| Post | 148,231 | 7.4% |
| Read | 119,392 | 6.0% |
| Require | 83,138 | 4.2% |
| Make (a hole) | 64,608 | 3.2% |
| Tell, Decide, TellFact | 95,431 | 4.8% |

- 59% of the steps are a question's call and return through the
  engine.
- Of 398,032 rules run, 134,295 were distinct questions in their block.
  The same question asked again is mostly the explanation's second run
  (below).

### The explanation runs the block again

- A block the engine refuses runs again from its start to explain it
  (`Machine::run`, `any_taken_back`).
- 1,212 of the 2,468 blocks ran twice. That is 984,804 of the 2,171,768
  steps (45%).
- Without the runs that reached the bound, it is 31%.
- In the prelude, 43 blocks the measure says stand were run twice.
- Four of the six runs that reached the bound did so in the
  explanation:
  - `natural_product_swaps_middle_factors`: 921 steps, then 130,151
    explaining;
  - `integer_product_expands_by_parts`: 2,494 steps, then the rest;
  - two blocks of `matching/hypotheses.lus` and
    `matching/refined_call.lus`.

### The three heavy programs

**`deep_rows`, the block `differ`.** 1,786 steps took 474.6 × 10⁹
instructions and held 2.215 GB.
- Conversion was taken up 2.0 million times within those steps. It
  paused 2,879,721 times, 2,791,296 of them to have the engine sort a
  set (`in_order`).
- The set is the atoms of a level: `values.rs`, `level`, reached for
  each universe level conversion builds. It nearly always holds one
  atom.
- Each pause copies the run's whole stack of frames out and back, 98 KB
  on average: 282.8 GB copied in all.
- Each pause also moves the run's region into the block's `Kept`,
  which frees nothing until the block ends: 1.13 GB of regions and
  352 MB of arrays.
- A sample of the process: `memmove` 36% of the busy samples,
  `give_back_to_start` 7%.
- **Experiment** (`LUMINUS_ORDER_INLINE`): a level of one atom is read
  without the engine.

  | | Base | One-atom level read in place |
  |---|---|---|
  | Pauses | 2,879,721 | 1,196 |
  | Frames copied | 282.8 GB | 1.8 MB |
  | Regions kept | 1.13 GB | 79 KB |
  | Held | 2.215 GB | 523 MB (−76%) |
  | Instructions | 474.6 × 10⁹ | 302.0 × 10⁹ (−36%) |
- What stays is conversion itself:
  - 100.7 million lookups of the interned values, which made 75 KB of
    new ones (about 1,500 lookups for each of the 65,536 levels
    compared);
  - 22.3 million hits of the memo of weak heads;
  - in the sample, the debug cipher of handle numbers (`Numbering::index`)
    10%, and the comparisons of intern hits 13%.

**`literals/floats.lus`.**
- `tenth_bits` and `negative_zero_bits` end at the fault `Unmeasured`.
  `half_single_bits` reaches 4 GB.
- Both come from one walk.
  - A `Tell` is planned by `holes_in` (`store.rs`), which walks the
    told value through `Rules::shape`.
  - The checker shows the engine a literal `n` of the `Natural` as
    `Successor` of the literal `n − 1` (`holes.rs`, `term_shape`).
  - The literal and its predecessor are one node deep, so a part does
    not lie below its value: `Unmeasured`. That refuses good programs.
  - For `half_single_bits`, the told value goes down 1,069,547,520
    successors one at a time. At the kill, one `plan` had run
    348 × 10⁹ instructions, interned 29,042,544 `SolutionNode`s
    (1.16 GB) and written as many terms.
- `holes_in` also walks a shared part once for each path to it, and
  walks parts that mention no hole. The store already keeps that flag
  for each value (`mentions_hole`, O(1)).

**`library/rounding.lus`.** Its 4 GB is not the new core's.
- The base binary's own `luminus check` passes 4 GB on it.
- A sample: 12,314 frames in `luminus_kernel`'s evaluation run for
  today's elaborator, 11,600 in `luminus_elaborator`, 22 in
  `luminus_checker`.
- No measured block of the core reached it before the cap.

### Acceptance in the samples

- **The prelude's first 89 blocks:** 55 stand. 17 are `Malformed`,
  every `type` with constructors (`Option`, `Result`, `Order`…). 17
  end at a `FedBack` fault.
- **`elaboration/`:** 265 of 472 stand. Of the rest:
  - 70 `FedBack(Hole)`;
  - 50 `Malformed`;
  - 22 `Entries`;
  - 20 `Attribute`;
  - 12 apart at a tuple pattern;
  - 10 `Mismatch`.
- **`FedBack(Hole)`** is a barrier that froze a hole that a rule still
  waiting would tell. `one-order.md` sampled them: nearly all are holes
  that stand for a node whose `Elaborate` had not told them yet.
- **The runs that reach the bound** in `matching/` are a search that
  does not end. One took 29,885 decisions at barriers, opened 3,237
  trials and made 15,645 holes as parts of imitations. Each census
  there read 1,700 groups, so groups are not given back as the search
  goes.

### Bytes

- An ordinary block holds under 20 MB in the core.
- What grows past that is three things: regions kept at pauses
  (`differ`), the unary walk of numbers (`floats`), and today's
  elaborator (`rounding.lus`).
- Across the samples, 263 million intern lookups made 32 MB of new
  values.

## The problems: what the best do, against our counts

### 1. Holes and their equality

**Ours.**
- Classes of holes are a union-find in each view: a chain of forests,
  one per group, with no path compression, so a find costs O(log n) in
  each group of the chain.
- A tell meets the canonical members of two classes and takes them
  apart.
- After every step, the views that merged are walked for a cycle
  (`step_ends`, `cycle_through`): 21,676 instructions a step on
  `elaboration/`, growing with the block (10k to 59k).

**Others.**
- *Lean 4.* An assignment is an entry of a persistent map, read in
  O(log n). `instantiateMVars` writes back what it instantiated. Long
  chains of delayed assignments made it quadratic, and Lean PR #12233
  makes it linear: two passes, the substitution fused into the
  traversal, a cache kept across substitutions (read). Delayed
  assignments are still not cached (PR #16129, `grind`: 180 s to 23 s
  once instantiated once) (read).
- *smalltt.* A solved meta is a top-level definition, forced where it
  is read. The occurs check visits only the solutions of the metas
  still active, each at most once, "limited by the total size of all
  active meta solutions" (read).
- *Huet's unification closure.* A union-find over the terms, with the
  occurs check deferred to one test of acyclicity at the end, almost
  linear (Huet 1976; Martelli and Montanari, TOPLAS 1982) (recalled).

**What moves our count.** A cycle can be made only by a tell that puts
a hole under a value of its own class. Check it at that tell, over the
holes of the told value (the flag `mentions_hole` skips the rest). Or
check once for each barrier, as Huet does at the end. Either removes the
walk of each view at each step.

### 2. Waiting and waking

**Ours.**
- The index of readers wakes only what waits on what changed, O(the
  waiters). That is better than Agda, which scans every sleeping
  constraint at each assignment, or Lean, which polls its pending list
  in passes (both in `holes.md`, `lean-rocq.md`).
- But a decision is found by a census of the whole block:
  `engine_move`, then `group_decision` again for the same step. That is
  23,470 instructions a step on `elaboration/` and 354,343 in the
  prelude's large blocks.
- The census also misses a producer. A hole that stands for a node has
  an `Elaborate` that will tell it, and the barrier does not wait for
  it. That is `FedBack(Hole)`.

**Others.**
- *Oz.* A computation space is stable when neither it nor a descendant
  has a runnable thread, and no binding in an ancestor can wake one
  (Van Roy and Haridi, arXiv cs/0208029, read in a search's summary).
  DFKI Oz tests a space for stability when a thread ends, since it may
  have been the last; only threads below the current space are woken
  (Mehl, Scheidhauer and Schulte 1995, read in a search's summary).
  That the test reads a count of runnable threads and of suspensions
  on variables outside the space, kept as threads start and stop, is
  recalled (Schulte, *Programming Constraint Services*, LNAI 2302,
  ch. "Implementing Spaces"), not read.
- *Gecode and Mozart's propagators.* A fixpoint is the empty queue of
  propagators (Müller's thesis, read in a search's summary; Schulte and
  Tack, TOPLAS 2008, recalled).

**What moves our count.**
- Keep, for each group, the number of tasks inside it that can step,
  and the number of its waits on targets made outside it. Update both
  where a task is woken, waits or ends.
- A group is stable when both are zero. Settled is the same,
  propagated up the chain. That is O(1) a change in place of
  O(the block) a decision.
- A hole made for a node counts its `Elaborate` as a wait made inside
  until the action ends, so no barrier reads it before.

### 3. Decisions taken late: defaults and instances

**Ours.**
- One decision at a barrier, then propagation, then a new census:
  55,578 decisions over the samples.
- In the run that reached the bound in `matching/`, 29,885 decisions
  each read 1,700 groups.

**Others.**
- *Lean.* Default instances are a late pass of the pending list
  (`SyntheticMVars.lean`; `lean-rocq.md`). Type classes are resolved
  by tabled resolution, with each goal's answers kept in a table
  (Selsam, Ullrich and de Moura, 2020, recalled).
- *GHC.* Defaulting runs once, at the end of a binding group
  (recalled).

**What moves our count.** `engine.md` itself shows that two decisions
that read nothing of each other commute. So take every independent
decision of the least stage at one barrier, with one census, or with
none once stability is counted (2). The count of barriers then follows
the chains of dependent decisions, not every hole.

### 4. Trials, and taking a trial back

**Ours.**
- A trial copies everything inside its frame: tasks, groups and
  waiters. That is 18,972 trials and 0.03% of the instructions, so it
  is not the gap now.
- The explanation is: a whole second run of a refused block, 45% of
  the steps. Groups of failed trials stay, and the census reads them
  (1,700 a census in `matching/`).

**Others.**
- *Lean and Rocq.* The state is persistent, so it is saved and given
  back in O(1) (`lean-rocq.md`).
- *OCaml's type checker.* It keeps a trail of the writes and undoes
  them (recalled).
- *Persistent union-find* (Conchon and Filliâtre, 2007). A union-find
  over Baker's rerooted arrays, with backtracking in the cost of what
  changed (recalled).
- *CDCL SAT solvers* (GRASP, Chaff, MiniSat). Each assignment keeps
  the clause that forced it, one pointer as it is made. A conflict is
  explained by walking back from it over those reasons alone, with no
  search run again (recalled).

**What moves our count.** Keep each tell's sources in the first run, as
the CDCL reason is kept: the place of its run and what the run read,
named and not copied, which is what explaining keeps today. The run is
then its own explanation. The 31–45% of the steps that run again go,
and so do the four explanation runs that do not end. A failed trial's
groups are dropped when it is given back.

### 5. How terms and values are held

**Ours.**
- **Every value is interned.** Each value made is hashed and looked up,
  and nothing is freed. The lookups hit almost always: 263 million
  lookups made 32 MB of new values. A hit compares whole nodes
  (`memcmp`, `Node::eq`: 13% of `differ`'s samples).
- **Numbers are unary to the engine.** A literal is `Successor` of its
  predecessor in every walk of the engine. That is the `floats` fault
  and the 4 GB.
- **A pause copies the run's whole stack.** The frames are copied out
  at the pause and back where the run is taken up: O(depth) per pause.
  In ordinary blocks this is 1.2 KB a pause. In a deep comparison it is
  98 KB, and 283 GB in all.
- **A read of unchanging content costs a pause.** 26% of all pauses
  (521,105 of 1,967,729) are a `Description` or an `InOrder`, which the
  engine answers in place but only after the pause.
- **A debug cipher numbers every handle** (`Numbering`): 5–10% of the
  samples where conversion is heavy.

**Others.**
- *smalltt.*
  - It does not hash-cons. "Hash consing alone is inadequate for
    eliminating size explosions … it does not handle beta-reduction",
    and it costs on every value. Sharing comes from glued values
    instead: each top-level unfolding is kept folded and unfolded, and
    the work is shared between the two.
  - One evaluator serves every purpose.
  - On its benchmarks of elaboration it is 40 to 400 times faster than
    Agda, Lean and Idris, and 6 to 19 times faster than Rocq (README,
    read).
- *Lean.*
  - `Nat` literals are numbers, never unfolded.
  - `isDefEqOffset` (`Meta/Offset.lean`, read) reads `e + k`,
    `Nat.succ e` and a literal as an offset, and solves
    `?n + 1 =?= 5` as `?n := 4` by one subtraction. A unary
    `succ` tower is never built.
- *OCaml 5's fibers* (Sivaramakrishnan et al., PLDI 2021, read).
  - A computation that suspends keeps its own stack segment on the
    heap, 16 words at first, doubled by copying where it overflows.
  - "Continuations are captured without copying frames". Resuming one
    is 11 ns, whatever its depth.
  - They are one-shot: a copy is made only where asked, which
    Bruggeman, Waddell and Dybvig (PLDI 1996) showed costs no more
    (recalled).

**What moves our counts.**
- **A run waits on its own stack segment.** A pause swaps the stack in
  use and copies nothing. The frames are copied only for a trial, which
  is the one place that resumes a run twice. This needs no change to
  `#[waits]` or to the rules.
- **A read of content that never changes is a call.** `in_order` and
  `description` read only what the engine's table of holes holds, and
  that table only grows. Hand that table to the reader as a shared
  read, so the run never pauses for it. The experiment did the trivial
  case only, a level of one atom, and gave −36% instructions and −76%
  bytes on `differ`.
- **A literal is a leaf to the engine:** a head with no parts. The view
  of a number as `Successor` lives in the unifier alone, as Lean's
  offset rule, where a pattern of a constructor meets a literal.
- **`holes_in` skips a part that mentions no hole and visits a shared
  part once.**
- **Hash-consing goes where a count shows a repeat.** Values are not
  interned as they are made. Equality is a pointer test, then
  conversion. The memo stays keyed by what was read (`ReadUnder`),
  where it hits.

### 6. Memory

**Ours.**
- What a rule keeps (`Kept`) grows for the whole block.
- A run's region moves into it at every pause (`region.rs`, `keep_in`),
  so a run that pauses a million times keeps a million regions. That
  is 1.13 GB in `differ`.

**Others.**
- Lean's and smalltt's runtimes free what no one reads. OCaml's fiber is
  freed where its computation returns (read).

**What moves our count.** A paused run owns its region and its stack
segment, and both are freed where the run ends, or where a trial that
holds them is given back. The `Kept` of the block holds only what a
rule keeps on purpose.

## The changes, ranked by what each gains for its work

Each says what it replaces, the count it moves, and whether it depends
on the choice between the two designs.

1. **The debug nets run once a block, or on one step in 64, as the
   pause trial already does.**
   - *Replaces* `well_formed` and `fault_now`'s whole check after every
     step. `well_formed` is also quadratic inside: for each class, it
     walks every member of each group inside.
   - *Moves* 79% of the core's instructions on `elaboration/`
     (106.5 → 20.6 × 10⁹, measured) and 92% over all samples. The
     process goes from 146.0 to 59.8 × 10⁹ on `elaboration/`
     (measured).
   - *Work:* small.
   - *Design:* independent.
2. **A pause copies nothing, a read of unchanging content is a call,
   and a run owns its region.**
   - *Replaces* the copy of the frames at each pause, the pause for
     `in_order` and `description`, and `keep_in`.
   - *Moves* `differ` by −36% instructions and −76% bytes for the
     smallest case (measured). Over the samples it moves 2.39 GB of
     frames copied and 36 MB of regions kept, and 26% of all pauses go.
   - *Work:* medium. The stack segment is in `luminus_rules::runs`
     alone.
   - *Design:* independent.
3. **A question answered with no wait is a call inside the asking
   run.**
   - *Replaces* the engine's step for each `Ask` and each `Return`.
     Rounds and cycles of questions read the list of open questions the
     run already carries (`asked`).
   - *Moves* 59% of the steps, and so 59% of every cost per step that
     the engine still pays after 4 and 5. Estimated, not measured.
   - *Work:* medium.
   - *Design:* independent. In one order it is direct. With barriers,
     a question run inside its asker must still be seen by the census
     as the asker's task, which it is: it runs in the same task.
4. **Stability counted as it changes, with the producers counted.**
   - *Replaces* the census of the block at each decision, twice a
     decision, and the barrier that does not wait for a node's
     `Elaborate`.
   - *Moves* 23,470 instructions a step on `elaboration/` (a quarter of
     the engine's cost per step) and 354,343 in the prelude's large
     blocks: the cost that grows with the block. It also moves the
     `FedBack(Hole)` refusals: 70 of 472 in `elaboration/`, and 769 of
     4,263 in the brief.
   - *Work:* large.
   - *Design:* this is the barrier design's alone. In one order a block
     decides where its queue is empty, O(1), and a node's `Elaborate`
     is in that queue, so the census and this `FedBack` go with the
     design. The independent decisions of 3 taken at once fit either.
5. **The explanation is kept in the first run.**
   - *Replaces* the second run of each refused block.
   - *Moves* 45% of the steps over the samples (31% without the runs
     that reached the bound), and four of the six runs that reached the
     bound.
   - *Work:* medium. What explaining keeps is already written; it is
     kept always, and the order the explanation takes is the run's.
   - *Design:* partly. In one order the run is already in one order,
     which is what the explanation needs. With barriers, the run's
     order is any order, so a kept explanation must be read in the
     explanation's order at the end, a sort of what was kept.
6. **Numbers are leaves to the engine, and `holes_in` reads flags.**
   - *Replaces* `term_shape`'s `Successor` for literals and offsets in
     every walk of the engine, and the tree walk of `holes_in`.
   - *Moves* the `Unmeasured` refusals of the float programs and their
     4 GB: 29 million `SolutionNode`s at the kill (measured). The plan
     of a tell becomes O(the holes told), not O(the value).
   - *Work:* small.
   - *Design:* independent. Both designs take values apart through
     `shape`.
7. **The cycle check at the tell, not at each step.**
   - *Replaces* `step_ends`' walk of every view that merged.
   - *Moves* 21,676 instructions a step on `elaboration/`, growing to
     59,023 in large blocks.
   - *Work:* small to medium.
   - *Design:* independent.
8. **Values not interned as they are made.**
   - *Replaces* the hash and the lookup of each value made, and the
     debug cipher read on each handle.
   - *Moves* 263 million lookups over the samples, and 13% (compares)
     plus 10% (cipher) of what is left of `differ` after 2. It is about
     29 lookups a step in ordinary blocks, so the gain is in deep
     comparisons.
   - *Work:* large: identity becomes pointer equality and conversion.
   - *Design:* independent.

**Taken together.** 1 is a switch of where a check runs. 1 and 2 bring
`elaboration/` from 106.5 to about 14 × 10⁹ instructions in the core.
After them, the engine costs about 65,000 instructions a step against
the rules' 13,000. Changes 3, 4 and 7 take the three largest parts of
that (the steps, the census, the walks). Changes 5 and 6 are about
which programs end and stand, more than their speed.

## What was read and what is recalled

**Read now:**
- the smalltt README (glued evaluation, no hash-consing, its
  benchmarks);
- Lean 4 PR #12233 (`instantiateMVars` in two passes);
- the summaries in a search of Lean PRs #16129, #15930, #16543 and
  #16582;
- `Lean/Meta/Offset.lean`;
- "Retrofitting Effect Handlers onto OCaml" (PLDI 2021), in ar5iv's
  text;
- in a search's summaries only: the definitions of stability of Oz
  spaces (Van Roy and Haridi; Mehl, Scheidhauer and Schulte 1995;
  Müller's thesis).

**Read in earlier rounds and taken from their notes:** `holes.md`
(elaboration-zoo, smalltt, Agda, Idris 2, Gundry and McBride, Abel and
Pientka) and `lean-rocq.md`.

**Recalled, not read again:**
- Schulte, *Programming Constraint Services*: stability counted by
  threads and suspensions;
- Schulte and Tack, Gecode's propagation;
- Huet 1976 and Martelli and Montanari 1982 (the acyclicity checked
  once);
- Conchon and Filliâtre 2007 (persistent union-find);
- CDCL's kept reasons (GRASP, Chaff, MiniSat);
- Bruggeman, Waddell and Dybvig 1996 (one-shot continuations);
- Selsam, Ullrich and de Moura 2020 (tabled type classes);
- GHC's defaulting;
- OCaml's trail of the type checker.

The PDFs of the OCaml paper and of Conchon and Filliâtre could not be
read as files.
