# Wave 5: an unknown is an entry of the context

On `refactor/unknowns-are-entries`, from `refactor/kernel-shape`. The
wave is not whole: this file is what a next session needs, and goes
when the wave closes. A session goes on from the first step not done,
and marks each step done here as it commits it.

## The state to reach

One `Check`, one type of value, no `Run`. An unknown is an open entry
of the context the kernel holds. What a rule asked whoever runs it is
data the check was given; what a rule told it is part of what the rule
answers, kept by the check where the driver reads it.

## What an entry is

An entry is bound (a variable of the region, `Local`), defined (a
local with a value: a binding, or a variable a refinement defines) or
open: an entry of the table of open entries, which may be given a
value once. The table is the kernel's, one row per entry, at the index
of the `luminus_terms::Unknown` that names it:

- its type, a value of its scope; none for an entry that stands for the
  kind of a function type, which has a kind for value;
- its scope: the environment it was made in and the depth of the
  builder there (`TermBuilder::unknown_depth`, which stays the one place
  of the depth);
- its value once given: a term of its scope (the builder's
  `solutions`, which stays the one place of it), or the kind found.

This keeps what "applied to nothing" gives today. A value of the entry
is the entry and the environment it is read in (`Flexible`), so it is
read in another environment with no copy. A value given is a term of
the entry's scope, evaluated in the environment it is read in. Read
where binders differ in value from its scope, it is given over the
variables that differ, each met once, with no approximation
(`solve_to_spine`, `quote_renamed`): that is a function of the kernel
over the table, as now.

The precedents hold a metavariable so. Matita's `metasenv` entry is a
context and a type, and its `substitution` entry a context, a body and
a type (`ng_kernel/nCic.ml`), given to the kernel as data, which never
assigns. Sixty's `Entry` is `Unsolved type` or `Solved term type`, one
table by index (`src/Elaboration/Meta.hs`). Idris 2 makes a hole a
global `Hole numlocs` that becomes a `PMDef` (`Core/Context/Context.idr`).
Each closes the type over the context, as a function type of the
locals. Ours does not need to, since the entry is read in its scope's
own environment (Gundry, McBride and McKinna: `α : T` and `α := v : T`
in the ordered context, which only grows).

What only the elaborator knows of an entry stays the elaborator's,
keyed by the entry: its purpose, its place, what waits on it, whether
it is dead, the refinement it was made under, the stage that answers
for it (`unknowns.rs`, `UnknownEntry` without `type_` and `standing`).

## Giving a value

One function of the kernel gives an open entry its value: it checks the
value has the entry's type, in the entry's scope, and refuses a second
value, a bound entry, and a value that reads what the scope cannot
(`Wrong::Given`, with what is wrong). `solve_to`, `solve_to_spine` and
the raise of the writer go through it. Freezing is that substitution for
every entry (`freeze` writes each value where its entry stood) and
refuses a block with an entry still open; it types nothing.

## How the kernel that admits is kept from an open entry

Today the type of unknowns of `Kernel::admit` is `Never`. With one type
of value that guard is gone, and its place is this: **an open entry is
made only by the `Writer`**, the builder of the block in work, which
numbers it and knows its depth. A check over a frozen block is made
from the `Block`, whose forms have `Never` at an unknown (`Read for
Block`), and holds no writer, so nothing in its reach reads or makes an
open entry. No file of `rules/` or `oracle/` names the writer, which
`structure.rs` holds already. The other way the brief offers, the kind
of entries a parameter of the context of no size, puts the parameter
on whatever holds the context, which is the check: that is a generic
`Check` again under another name.

## What each method of `Run` becomes

Data the kernel is given before it runs, or reads off the block in work:

| Method | Becomes |
|---|---|
| `whole`, `declared`, `former_whole` | functions of the kernel over the block in work and where the rules stand on its clock, which the driver sets (`Check::stand_at`): admission at the position of each member, the elaborator after all it wrote |
| `address` | given when the check is made |
| `rules`, `any_rules` | the rules in force, given as data and set by the driver for each block |
| `acts`, `decided` | what the block in work states (`set_acts` with "not decided" kept by the writer), and the statements reserved in front, which are open entries |
| `stated`, `content_of`, `cells_of` | the members of the roles and the table of instances, given as data; the writer writes the import |
| `imported`, `root`, `writing` | the block in work held by the check: a frozen block, or the writer with its imports |
| `solution`, `unknown_type`, `level_of`, `kind_unknown`, `kind_found`, `made`, and of `Writes` `home`, `within`, `open`, `made_beside`, `made_here`, `now_solved` | the table of open entries |

Part of what a rule answers, kept by the check where the driver reads it:

| Method | Becomes |
|---|---|
| `read` | the reads of the block, one door: a list on the check, each read once, in order |
| `leans`, `site_made` | lists on the check, at the place the driver said it stands |
| `fitted` | the two types, answered with the refusal of `fits` |
| `kind_waits`, `kind_stands` | the kind of a function type is an open entry; a question of a kind that waits is a step that waits on it |
| `stands_for` | a pair to make one, answered as a blocked pair is |

A function of the kernel itself: `written_back` (quote), `walks` (the
oracle's tries, given to the kernel's driver as data), and of `Writes`
`attempt`, `keep` and `give_up`, which the checkpoint covers once the
entries are the kernel's.

`Place`, the type of a place of the driver, becomes a number the driver
gives (`Check::stand`), which the elaborator reads back as its place.

**The one call left** is whoever finds the ranks of levels
(`oracle/facts.rs`, `Ranks`), asked as each fact comes. Weighed: the
answer steers the walk, since two mentions are one only where their
levels can be equal, so it cannot be data given before the walk. It is
no call up: it reads only what the kernel hands it, holds nothing of
whoever runs the rules, and is trusted for nothing (`check_table`
checks every fact against the ranks at the end). The facts themselves
are the kernel's, held by the check; the elaborator's walk keeps none.

## The order

Each step leaves the tree passing `compiler/check.sh`, and is one
commit or a few.

1. **Where the rules stand is data.** `Check::stand_at` sets the position
   on the clock of the block in work, how many members are declared and
   the `type` whose constructors are being written. `whole`,
   `declared`, `former_whole` read the block in work there. `address`
   is given when the check is made. Removes four methods.
2. **The rules in force and the actions are data.** Removes `rules`,
   `any_rules`, `acts`, and `decided` of a member.
3. **What a rule tells is kept by the check.** `read`, `leans`,
   `site_made`, `fitted`; `Place` becomes the driver's number.
4. **Roles and instances are data.** `stated`, `content_of`, `cells_of`.
5. **The open entry beside the unknown.** The table of entries in the
   kernel, `give` and its refusals, freezing that refuses an entry
   open, with tests of the kernel for each refusal. Removes the methods
   of entries, the kinds, and of `Writes` all but the trial.
6. **Levels and tries.** The facts held by the check; `Ranks` the one
   call; the oracle's tries as data. Removes `fact`, `one`, `field`,
   `definable`, `facts_mark`, `facts_undo`, `walks`. Done on
   `refactor/levels-are-the-checks`; see "Step 6".
7. **The block in work held by the check.** One `Work`: a frozen block,
   or the writer. A rule writes its node one way. Removes `root`,
   `writing`, `imported`, `written_back`, `stands_for`, `Writing`,
   `Writes`.
8. **The parameter goes.** `Value`, `Typed`, `Refusal`, `Blocked` and
   the rest lose the type of unknowns; `Check<R>` is `Check`; `Run` is
   gone. A read that needs the value of an open entry answers that it
   waits on the entry, made where the value is read and carried by its
   type to the step that waits, in place of each branch on
   `Stuck(unknown)`.
9. **The text.** `compiler/CLAUDE.md`, `architecture.md`, the guides of
   the kernel and of the elaborator, the headers, `structure.rs`.

The cost of one check of the base of the library
(`luminus check --root std=library library/prelude.lus`, dev profile)
is read before and after each step that changes what a value or a
context holds.

| After | Instructions | Peak footprint |
|---|---|---|
| the tip of `refactor/kernel-shape` | 21.77 G | 45.4 MB |
| step 1 | 21.77 G | 46.1 to 46.3 MB |

The footprint moves by about a megabyte between two runs of the same
binary, so step 1 holds nothing new: a `Standing` is twelve bytes in
the state of a check.

## Where it stands

**Step 1 is done.** The evaluation state holds where the rules stand
(`evaluate.rs`, `Standing`): the position on the clock of the block in
work, how many members are declared, and the `type` whose
constructors are being written. `Check::stand_at` and `Check::forming`
set it. `whole`, `former_whole` and what a mention of a member of the
block in work reads (`declared_here`) are read off the block in work
there. The kernel stands at each member's type, then at all of them
declared for what they owe, then at each body; the elaborator stands
after all it wrote, and says the `type` it forms where its statement
writes the constructors (`definition.rs`), clears it where a statement
starts, and sets it aside while it reads a role (`roles.rs`). The
elaborator's own copy of which cycles are whole (`Cycles::whole`) is
gone: what the builder states (`close_cycle`) is the one place. The
tests of the kernel that said a member is whole or declared ahead now
write the block that way and stand at a position.

## What the next step needs

**Step 2, the rules in force and the actions.**

- `Rules` is a persistent map, so a copy is O(1). The kernel's run
  reads the rules its block states, for every head. The elaborator
  reads, for a head of the block in work or of a block of its file
  (`Names::holds`), the rules of the file so far (`names.rules`), and
  for any other head those of the module of the head's block
  (`Program::rules`, through `Program::home`), none where it has no
  module or no rule. The questions asked of a rule (`rule_stands.rs`,
  `Proposal`) are given the second as a closure (`beyond`), which is
  itself a call to remove. As data: the rules of the file, and the
  rules of the module of each block of another file, by the address of
  the block, a persistent map the program keeps as it adds a module.
  A block of a shape has no module, and reads none.
- `address` names the block in work in a `Symbol` (`computation.rs`):
  give it with the rules.
- `acts`: the elaborator keeps what it decided in `decided:
  Map<Member, bool>` (`decide_by_type` at a type, `actions.rs` when the
  block ends, which also states it with its rank, `set_acts`). The
  builder can keep it, as what the block in work states so far, and
  answer none for a member not decided.
- `decided` of a statement reserved in front reads the elaborator's
  `logs.reserved`, keyed by the unknown that stands for the part: it
  belongs to step 5, where that unknown is an entry.

**What step 1 showed.** The kernel's run counted the members declared
after each, so the settle after the loop of types read every member
declared. Moving the count to the check, the loop stood one short, and
a constructor's own type was read as undeclared there. A test of the
kernel caught it at once. Where the driver stands is a fact each place
it moves to must say whole.

## Step 6

**Done.** No method of `Run` is about levels or tries.

- The facts are the check's (`rules/facts.rs`, which moved there from
  `oracle/`). `Check::new` keeps no fact and answers yes, as the
  elaborator's walk and the run of the kernel's tests do: their calls
  did not change. The kernel's walk is made by `Check::keeping`, given
  a `Keeping` (the facts and who finds the ranks, which `Keeping::new`
  cannot be made without) and the tries, and gives the `Keeping` back
  when its walk ends. Only a `Keeping` states the levels of a block
  (`finish`), and only `Check::keeping` gives one back, so a check that
  keeps none cannot be asked to. The rules ask the check: `fact`,
  `instances_one`, `field_of_sort` and `sort_definable` in `level.rs`.
- The checkpoint names the facts with the rest (`FactsMark`: where the
  trail stood and which site was blamed), so a try is rolled back by the
  checkpoint alone. The trial of conversion keeps the same mark.
- The tries are data the check is given when it is made, and the
  driver (`infer`, `check`) tries them where it first walks a term
  (`try_alternatives`, `rules/tries.rs`, moved from `oracle/`).

**What step 6 settled that the design had not.**

- *The tries need the reader.* A try answers `Read` where its term was
  read before the driver walked it, so every read of a term of the
  block is noted, and every read goes through the block in work as the
  run reads it (`Run::Root`). So the tries stay the reader the admission
  reads through (`Reading` for `&Trying`), and the check is given the
  same object, read off that reader once when the check is made
  (`Reading::tries`): one object, so the tries and the notes cannot
  disagree. At step 7 a block with tries is one kind of `Work`, and the
  field `tries` of the check is read off the `Work`.
- *An alternative that waits.* The driver is generic until step 8, so a
  try can meet `Refusal::Stuck`. It answers `Stood`: nothing refused it
  where it stands, so the oracle checks it whole. The kernel's walk, the
  only one given tries, meets no unknown.
- *The trial of conversion takes back the site it blamed too.* It took
  back only the facts before; one mark of the facts is one thing to
  take back. Every report of the oracle and of the programs is the same.

**`Ranks`, weighed again.** It stays the one call: its answer steers
the walk where a rule asks, it is handed in by the proposer and reads
nothing of whoever runs the rules, and a wrong answer can only refuse.
It is a reader by its type (`refactor/the-kernel-ties-its-levels`): it
is handed the facts by a shared reference, each level by its path, and
names the levels its search reaches in its own state. Two mentions made
one are one link, kept once and read where a level under one is read
(`Facts::linked`); the kernel keeps no fact of a link a level at a time,
and neither may the ranks. The top of `level.rs` says why the check of
the table misses no cycle so: it reads every link from every level the
block raised, and a level no block raised has one rank under both
mentions. The oracle's `Untied` shows every mutant refused for its
levels with ranks found through no link, and each is refused. On one
check of the base of the library the facts asked stay 31,993 and the
pairs made one 11,608; the facts kept go from 10,628 to 7,424, the edges
stated from 10,578 to 7,400, the ties from 28,782 to none, the levels
the kernel names from 31,056 to 29,681, and the ranks name 16,508 of
their own; 21.72 to 21.80 G instructions and 45.9 to 46.4 MB before,
21.53 to 21.66 G and 44.5 to 45.4 MB after.

**Costs.** One check of the base of the library, dev profile: 21.83 G
instructions and 45.3 to 46.0 MB before, 21.72 to 21.80 G and 45.9 to
46.4 MB after, the footprint moving by about a megabyte between two runs
of one binary. A check that keeps no fact holds two words more (a box
and a reference, both empty); a fact costs one test more.

**Shared lines.** In `Run` (`run.rs`) the seven methods and the
imports of `Level`, `Instance`, `OneKind` and `Environment`. In
`Admission` (`admit.rs`) its fields `levels` and `ranks`, its `new`,
and its methods `walks`, `fact`, `one`, `field`, `definable`,
`facts_mark` and `facts_undo`. In `Check` (`check.rs`) the fields
`keeping` and `tries`, their lines in `new`, `checkpoint`, `rollback`
and `Checkpoint`, and `Check::keeping`. The elaborator's run and the
run of the kernel's tests did not change.
