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
   Done; see "Step 4".
5. **The open entry beside the unknown.** Done; see "Step 5". The table of entries in the
   kernel, `give` and its refusals, freezing that refuses an entry
   open, with tests of the kernel for each refusal. Removes the methods
   of entries, the kinds, and of `Writes` all but the trial.
6. **Levels and tries.** The facts held by the check; `Ranks` the one
   call; the oracle's tries as data. Removes `fact`, `one`, `field`,
   `definable`, `facts_mark`, `facts_undo`, `walks`. Done on
   `refactor/levels-are-the-checks`; see "Step 6".
7. **The block in work held by the check.** Done; see "Step 7". One
   `Work`: a frozen block, or the writer. Removes `root`, `writing`,
   `imported`, `written_back`, `stands_for`, `Writing`, `Writes`.
8. **The parameter goes.** Done; see "Step 8". `Value`, `Typed`,
   `Refusal`, `Blocked` and the rest lose the type of unknowns; `Check<R>`
   is `Check`; `Run` is gone. A read that needs the value of an open
   entry answers that it waits on the entry, made where the value is read
   and carried by its type to the step that waits, in place of each
   branch on `Stuck(unknown)`: not done, see "What is left".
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
| step 2 | 21.71 to 21.77 G | 45.3 to 46.2 MB |
| step 3, with step 6 | 21.78 to 21.82 G | 45.2 to 46.3 MB |
| the imports (of step 7) | 21.82 to 21.85 G | 46.6 to 46.9 MB |
| the ranks merged, and step 4's stated mentions | 21.61 to 21.64 G | 44.2 to 44.9 MB |
| step 4 | 21.60 to 21.65 G | 42.5 to 46.1 MB |
| step 5, the table and `give` | 22.10 to 22.20 G | 44.7 to 45.6 MB |
| step 5, a value given once its type is shown | 22.12 to 22.14 G | 44.7 to 45.9 MB |
| the records of a block merged (`23ae4c15`) | 22.95 to 23.09 G | 45.7 to 51.2 MB |
| step 5, the given up read off the table | 22.96 to 23.00 G | 45.0 to 45.3 MB |
| step 5, the entries given told | 22.92 to 22.96 G | 44.8 to 44.9 MB |
| step 5, the kinds the check's | 22.94 to 23.06 G | 43.9 to 44.8 MB |
| step 5, the verdicts of reserved statements the check's | 22.99 to 23.02 G | 47.1 to 49.0 MB |
| step 5 done, the trial the kernel's, `bfe490a6` merged | 22.14 to 22.18 G | 44.9 to 48.8 MB |
| step 7 done, `e54ddbb1` merged | 21.45 G | 45.1 to 45.9 MB |
| the tip of `refactor/kernel-shape` at `0bf6b489` | about 21.2 G | about 44 MB |
| step 8 | 21.07 G | 42.3 to 43.6 MB |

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

**What step 1 showed.** The kernel's run counted the members declared
after each, so the settle after the loop of types read every member
declared. Moving the count to the check, the loop stood one short, and
a constructor's own type was read as undeclared there. A test of the
kernel caught it at once. Where the driver stands is a fact each place
it moves to must say whole.

**Step 2 is done.** The rules in force are data the driver gives
(`InForce`, `Check::rules_in_force`): the rules of the file, and a
persistent map the program keeps as it adds a module, from the address
of each block of a module that states a rule to the rules of the module
(`RulesByBlock`, `Program::rules`). A head is read in the map of its
block, or else in the rules of the file. The elaborator gives the map
only where a module below states a rule, so whether any rule is in
force is read off the two (`InForce::any`). `rule_stands` takes the map,
and its proposal holds no closure. A member of the block in work is
named by block zero (`Symbol::in_work`), so `address` is gone. Whether
a definition is an action is what the block in work states
(`Read::acts`, none where a builder has not been told): the elaborator
states an action by its type where it decides it (`decide_by_type`)
and every definition when the block ends (`actions.rs`), and its map
`decided` is gone. `Run::decided` asks only of a statement reserved in
front (`reserved_decided`), which step 5 makes an entry.

**What step 2 settled that this file had not.** The edge of a shape: a
block of a shape belongs to no module, and no file can state a rule on
its heads, since `definition.rs` refuses a rule whose head is not of the
file (LUS2051) and a shape's block is in no file. So reading the rules
of the file for a head of a shape finds none, as the module it lacks
would: the lookup needs no case for it, and needs no test of which file
a head is of. The kernel's own run named the block in work by the
address of the `Block` before it was put in an `Arc`, a number no other
check ever saw; zero serves the same, since a block reads only rules of
lemmas of blocks before it, which name none of its members.

**What step 2 showed.** Nothing in the cost moves: the rules are read
through two references the check holds, and the program's map shares
each module's `Rules`.

**Step 3 is done, but for `site_made`, which moved to step 4.**

- A place of the driver is a `Spot`, a number it gives and reads back:
  the count, the replay and their analyses lost their type parameter,
  and `Run::Place` is gone. The kernel's own driver gives zero; the
  elaborator packs its statement, whether it is a node, and the token
  or the node into 64 bits (`Place::spot`, `Place::of_spot`), so it
  keeps no table. A text is under 2^32 bytes, so no statement number
  reaches the 31 bits it has. `Cycles` stays generic over what an edge
  carries, since the kernel's own walk keys its edges by member.
- What the rules read of other blocks goes through one door of the
  evaluation state (`State::read_of`), each part once in the order it
  was first read, and the elaborator takes it from the check
  (`Check::take_reads`). Five places read another block; three of them
  were in `value.rs` and `evaluate.rs`, which the note did not list.
- The leans are a list on the check, taken back with a checkpoint as
  the elaborator's logs were (`Check::lean`, `take_leans`). The
  elaborator's own lean, where a call stands where it is
  (`front.rs`), goes through the same door, so there is one list.
- A fit that refuses answers the two types with its refusal
  (`Refusal::Differs(Wrong, Differ)`, `Mismatch` or `Unfitted`), and a
  part given back for a cast carries the type asked
  (`Mismatched(part, expected)`). `Run::fitted` and the elaborator's
  `differ` are gone. `Run::read`, `Run::leans` and `Run::fitted` are
  gone with it.

**What step 3 settled that this file had not.**

- *`site_made` moves to step 4.* A site is made by the writer where a
  rule asks (`new_site`) and by the elaborator where `Run::stated`
  writes the mention of a member it states it read (`stated_read`).
  The second is inside the call up that step 4 removes, so the kernel
  cannot see it made until `stated` is data and the kernel writes that
  mention through the writer itself. Done before, the list of sites
  would have two writers, or the check would guess which site is new.
  Step 4 makes every site pass through the check, and the list of
  sites at the spot the driver stands is then one.
- *A driver asks for the reads.* Kept by the kernel's own walk too,
  the reads cost 0.35 G instructions (1.7 %) and a megabyte on the
  base of the library, read by no one: the kernel's walk reads no more
  than the walk that wrote the block. So a check keeps them where its
  driver asks (`Check::keep_reads`), which the elaborator does.
- *What leaves an attempt given up.* A refusal now may hold two values
  of the region, and a refusal leaves an attempt given up (`stopped`,
  `Tried::GivenUp`). The elaborator's `differ` was emptied at give-up
  by hand. Now what may leave says what of it leaves (`Leaves::left`):
  a refusal leaves bare (`Refusal::bare`), and each container passes it
  on, so a value of an attempt given up cannot be named after it. The
  kernel's one give-up that returns its refusal (`proof.rs`) does the
  same.
- *A refusal that carries the types is matched with the bare one.*
  About fifty exhaustive matches turn a refusal into a `Wrong`; each
  takes the new case with an or-pattern. Two matches tested a bare
  `Mismatch` beside a catch-all, which the compiler cannot flag, and 33
  programs said a mismatch they should not have until both were found
  (`expression.rs`, `matches!`; `unify.rs`). A refusal answers
  `is_mismatch` for the one test of a mismatch whatever it carries.

**What step 3 cost.** Nothing that a run of the same binary does not
move. A `Spot` is eight bytes in an event where the kernel's place had
none and the elaborator's twelve or sixteen; the elaborator's reads
cost what they cost when its run kept them.

**What step 3 showed.** The elaborator named a mismatch with the last
pair a fit refused, which a bare `Mismatch` of another rule could find
stale; the types now come with the refusal that has them. No program
changed what it says.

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

## The imports

**Done**, a piece of step 7 brought forward. `Run::imported` and
`Writes::import` are gone, and so are the tables beside the builder's
in the elaborator, in `Proposal` (`rule_stands.rs`) and in the run of
the kernel's tests.

- The builder's table is the one table of imports: it holds each block
  as the program shares it, `&'s Arc<Block>` (`TermBuilder<'s>`,
  `Writer<'s>`), and freezing gives the frozen block a hold of its own,
  as it did. An import goes through the writer, the one door, whoever
  makes it: the elaborator, `Proposal`, quote.
- Whoever reads the block in work reads its slots: `Run::Root` is
  `Read + Imports<'s>` (`luminus_terms`, `form.rs`), which a frozen block
  shared for `'s` (`&'s Block`), a builder, a writer and the oracle's
  tries each answer from their one table. So the plain admission's root
  is `&'s Block`, read through a reference (`Read for &R`), and
  `Admission` holds no block beside its reader.

**What it settled that this file had not.** "One table the check holds"
is the builder's, read through the block in work: the frozen block is
its own table, so a second one held by the check would be a copy. The
check holds it once step 7 makes the block in work the check's `Work`.
The cost is the lifetime on the builder: a test that writes a block by
hand holds the blocks it imports as long as its builder, and a closure
that writes into such a builder is given its type by a function
(`writing`, `known_as`), since a closure's own annotation would make it
hold for every lifetime.

**Costs.** Nothing a run of one binary does not move: a slot holds a
reference where it held an `Arc`, and the elaborator's table of
references is gone.

## Step 4

**Done.** First half: the kernel writes every stated mention, and every
site is the check's. `Run::site_made` is gone, and `Run::stated` is
`Run::stated_member`: whoever writes the block names the member of a
role a rule asks for, and nothing more.

- The check reads or writes the mention itself (`known.rs`,
  `stated_read`). A frozen block states it, and the admission gives
  the check the table of its statements (`Check::reading_stated`,
  `StatedReads`), so `Admission` answers nothing of it. A run that
  writes is asked the member, but for the lemma of a rule, which names
  itself and is asked of no one; the check writes its mention through
  the writer, once a member, at a new site where its block has levels.
  The writing side is `Importing<'s>` (`typed.rs`), the twin of
  `Imports<'s>`: the writer imports, keeps the index from a slot to its
  stated mention, and `Reads` does neither. `Proposal` and the
  elaborator keep no table of mentions (`rule_mentions` is gone).
- Each site the rules make is kept on the check with the spot the
  driver stands at (`new_site`, `sites_made`, `take_sites`). That spot
  is `Check::standing`, set by `Check::at` with the count's and not
  swapped by `resume`, so it is where the elaborator stood
  (`standing_at`) when it placed a site itself. A refusal of levels
  reads its place from it (`kernel_refused`, `Place::of_spot`). A site
  made in an attempt given up stays in the builder, so the list keeps
  it, as `site_places` did; the checkpoint names both fields.

**What it showed.** `content_of` and `cells_of` are not the companions
the role `Array` states (`Known::Former`, `cells`), which the kernel's
own run reads: tried, `Content` read under the reading of the array's
mention shares the levels of that mention, and 17 programs then say
LUS2006 at `array_length` (`memory/valid.lus`, `tokens/heads.lus`
among them). The elaborator's mention of the role has a site of its
own, which is the general case. So they stay the members of the roles
`Content` and `List`, applied, and become data with the rest.

**Costs.** After the merge of the ranks and this piece together:
21.61 to 21.64 G instructions and 44.2 to 44.9 MB. Not measured apart.

**Second half: the member is data.** `Run::stated_member`,
`Run::content_of` and `Run::cells_of` are gone.

- A row is what a rule asks a member of the library by
  (`luminus_kernel`, `stated.rs`, `StatedRow`): a `Stating` and the
  member it names, the instance of a judgment or of `View` at a former
  among them, or `Content` or `List`. Each module keeps the members of
  its blocks by row (`Names::rows`, an `Arc<StatedRows>`), made where
  `Names::add` reads what each member that plays a role or is an
  instance is stated (`stated_row`). The check is given three
  references (`RowsInForce`, `Check::rows_in_force`, as `InForce`): the
  rows of the file, the program's persistent map from the address of
  each block of a module that has rows to that module's
  (`Program::rows`, as `RulesByBlock`), and the rows of the modules of
  roles below the file, each once (`Below::rows`, made with the set of
  their numbers). A row that names a member is read in the file, the
  module of the member named and the modules of roles below: the
  instance is in the module of its trait (a module of roles) or of its
  former, and a role in a module of roles. O(1) expected a table.
- What it gives is trusted for nothing: the stated mention is checked
  as before, and `Content` and `List` are checked to be stated
  `Known::Content` and `Known::List`. The kernel applies them itself
  (`Check::library_applied`): it imports the member through the writer
  with a site of its own where its block has levels
  (`Importing::import_at`), and applies the mention by the raw
  application, as a rule applies what it built.
- What a rule tells is the rows it asked, each once between two takes,
  in order (`Check::take_rows_asked`), not taken back by a checkpoint,
  as the reads are not. The elaborator reads them where a statement
  ends, where a definition's outcome is judged and where the block
  ends (`roles::rows_told`): each role a row read of a module of roles
  below is a role read (`roles_read`), and an instance row that rests on
  a declaration that failed makes the statement rest on it
  (`resolve::untyped`). `Names::stated`, `Elaboration::stating_role`,
  `Roles::count` and the elaborator's `role_applied` are gone.

**What it settled that this file had not.**

- *The trait of an instance row is read where the row is told.* The
  elaborator read the role of the trait (`role`, which notes the role
  read) before it looked the slot up; that read is now made by
  `rows_told` from the row, so `roles_read` holds the same roles, and a
  role read is noted where the statement ends rather than where the
  rule asked: `roles_read` is a set, read as one by `check.rs`.
- *An instance whose declaration failed* was made the statement's rest
  at the moment the rule asked; now at the end of the definition or of
  the statement. Where a statement both names a failed definition
  directly and asks a row that rests on a failed instance, the first is
  now the one named. No program changed what it says.
- *A row of the block in work is none.* An instance of the block in
  work answered no stated member before either (`InTable::Declared` of
  no block), and no module of the run can declare a slot the block in
  work declares, since only the module of the trait or of the former
  may and the other cannot name it.
- *`Content(held)` is applied raw.* The elaborator applied it through
  the rule of a call over values, which typed the mention and fitted
  `held` to its binder, a type; the kernel's check of an elaborator
  keeps no fact, so the fit decided nothing, and the type of `Content`
  is no longer read (`Part::Type` of it leaves `reads`).

**Shared lines.** `Elaborated` does not change. `Check::take_reads` no
longer holds the type of `Content` where the kernel applied it. The
check has three fields more (`stated`, `rows_asked`, and none for the
frozen block); the checkpoint names them.

**Costs.** 21.60 to 21.65 G instructions, 42.5 to 46.1 MB: nothing a
run of one binary does not move.

## Step 5

**In work: the table of entries and `give`.** Done:

- The table is the check's (`luminus_kernel`, `rules/entries.rs`): a
  row at the index of each unknown, `Entry::Of { type_, environment }`,
  `Entry::Kind` for the kind of a function type, or `Entry::GivenUp`.
  The depth and the value stay the builder's, each held once; the value
  is read off the block in work (`Read::solution`, which a frozen block
  answers by `Never`), so `Run::solution` is gone. Each maker makes the
  row: `unknown_here`, `unknown_beside`, the raise of the writer, and
  the kind of `kind_of`. `Run::unknown_type` and `Writes::home` are
  gone, read off the table (`Check::entry_type`,
  `Check::entry_environment`), and the elaborator's `UnknownEntry` lost
  its `type_`. The tells `made`, `made_here` and `made_beside` no
  longer carry the type.
- `Check::give_entry` is the one function that gives an entry its
  value. It refuses an unknown that is no open entry (none made, one of
  a kind, one given up), a second value, a value that reads a binder
  opened after the entry (`free_range` against `unknown_depth`), and a
  value the kernel's driver does not check at the entry's type in the
  entry's environment (`Wrong::Given`, `Given`). `solve_to`,
  `solve_to_spine`, `fill_unknown`, `settle_reserved`, `settle_late`
  and quote's `restrict` go through it; the proof of a hole is checked
  there already and gives the part it checked (`give_typed`, an O(1)
  read of the evidence); the raise gives its term at once
  (`give_part`), shown by the part or the statement that typed it.
  `Writer::solve` and `Writer::unsolve` are gone: a block written by
  hand gives its unknowns rows (`Check::declare_entry`) and values
  through `give_entry`.
- The checkpoint names the table: giving it up takes back each value
  given since and gives up each entry made since, so the elaborator's
  `Undo::Solved` is gone.
- A block that stands has no open entry (`Check::entries_open`, O(1)):
  the elaborator says LUS9003 before it freezes one that has.
- The kernel's tests: `an_open_entry_is_given_one_value_of_its_type_in_its_scope`
  gives each refusal, the checkpoint's taking back, and the count of
  entries open. The three tests that wrote values by hand give them.
- The oracle's table of refusals places the four `Given` as reached by
  no block (`refusals.rs`).

**What it settled that this file had not.**

- *The check of a value is a question asked aside.* Read as the
  kernel's driver reads a term of the block, it logs as such a read
  does: the leans, the reasons of actions, what may not end, the calls
  of copies. 18 programs said more (LUS4021, LUS5003, LUS6004). So the
  check runs under a checkpoint given up at once, and stands the writer
  back where it stood (`Writing::stand_back`), which the kernel's
  checkpoint does not name (one tuning panicked without it). The read
  that logs what a solution mentions of the block in work stays where
  it was (`written_read`, when quote wrote such a mention).
- *A check that waits.* Settled since: see "A value is given once its
  type is shown" below.
- *The check is by checking, not by inferring and comparing.* A value
  quoted from a function is no inferable term unless bound with its
  type (`with_its_type`), and a proof is checked against its goal: one
  rule, `read_at` with the type expected.
- *An entry no term holds is given up by the kernel.* Five places of
  the elaborator make a hole to ask a decider quietly or to try a
  proof, and drop it, outside any attempt, by marking it dead
  (`deciders.rs`, `equality.rs`, `measure.rs`). The table counted them
  open, and two programs that stand were refused for it
  (`matching/two_paths.lus`, `equality/shared_by_cases.lus`). The
  kernel gives one up (`Check::give_up_entry`): it refuses one with a
  value, and nothing may give it one after, whatever comes of the
  attempt around, as the mark was never taken back. The elaborator's
  `dead` was a second copy of what the table says (`Entry::GivenUp`);
  it is gone, read off the table (`Check::entry_given_up`, O(1)): five
  reads, the five marks at each give-up, and the mark at an attempt
  given up, whose checkpoint gives the rows up. `solved_so_far` answers
  how far it found the unknowns solved, read beside the check, and the
  elaborator keeps it (`seen_solved_to`).
- *Freezing's refusal is the elaborator's call on the kernel's count,
  for now.* A check is finished before the writer freezes the block,
  so the guard stands before `finish`. At step 7 the block in work is
  the check's, and freezing is the check's, and the guard moves inside
  it. A block that failed still freezes its names with entries open in
  terms it drops: blocks not whole hold up to three on the base.

**Done: the scope of an entry is its environment.** `Run::level_of`,
`Writes::within` and `Writes::open` are gone, and so is the elaborator's
clock (`Elaboration::sees`, the spans, the times a binder opened and
closed and an unknown was made).

- A frame keeps how many values stand outside it (`FrameNode::outside`),
  so the depth of an environment is O(1) and the value at a level is a
  walk of the frames inside the one that holds it (`Region::at_level`).
  A local the writer binds keeps the level of its binder
  (`LocalNode::level`, set by `Check::bind_local`, the one way a rule
  binds in the writer). A local is in a scope where the value of the
  environment at its level is the local (`Check::level_in`,
  `local_level`); one scope goes on from another where it holds the
  other's innermost value at its level (`scope_within`, `scope_open`).
- Chosen because it is plainly right: membership is a read of the
  environment the entry already holds, nothing is recorded beside it,
  and a binder entered again is the same frame. Over the base, before
  choosing, the walk was 2.4 frames a read (at most 8).
- The kernel's answers were held against the elaborator's tree at every
  read of the 418 programs before the tree went: the same everywhere.
- The printer names the scope now by the scope stack, and the scope of
  an unknown by the locals of its environment (`Check::scope_local`).

**Done: the entries made are told.** `Run::made`, `Run::kind_unknown`,
`Writes::made_here` and `Writes::made_beside` are gone. The check keeps
each entry it makes, how (`MadeAs`: here, beside another, raised, a
kind), the spot and the refinement in force (`Check::take_made`); no
checkpoint takes one back, since the elaborator's entries are indexed by
the unknown's number. The kind's unknown is the writer's
(`Writing::kind_unknown`, none for `Reads`).

- The elaborator's table has one door (`elaboration::unknowns`), which
  makes the elaborator's entry of each made first; the field is private
  to `elaboration.rs`. A step is read beside it (`elaboration::step`),
  since a step holds no entry. An attempt takes the list before it
  keeps or gives up, and a statement before it starts, so an entry is of
  the attempt and the statement it was made in.
- The elaborator's entry keeps where it stood in its statement
  (`InStatement`: what `self` and `Self` named, the aliases). Its scope
  is the kernel's: `standing_of` reads the environment of the entry and
  names it by the innermost binder of it the walk entered.
- *What this settled that this file had not.* The elaborator's scope is
  not the environment: the writer's environment holds binders the
  elaborator never enters (the depth differs in 386 programs), so the
  scope stays the elaborator's tree for its names, and only what an
  entry sees is the environment.
- *The refinement copy is gone.* `Elaboration::refined` and
  `sync_refinement` are gone; every reader reads `Check::refinement`.
  The copy lagged the check's at six reads over the programs (four where
  a walk waits, two where a comparison waits), and every program says
  the same with the check's.

**Costs.** One check of the base of the library: 22.10 to 22.20 G
instructions (from 21.60 to 21.65), 44.7 to 45.6 MB. The rise is the
check of each value given, 7,596 reads of a term with a checkpoint each:
2.5 %, what checking every value costs, and the count to read where a
next step answers the pairs beside instead. A row is two words and a
tag.

**Done: a value is given once its type is shown.** `Check::give_entry`
is one function, given the value and what showed its type
(`Showing`), and the elaborator's solving goes through it as before.

- What shows the type of each kind of value given, counted on the base
  of the library (7,617 values):
  - a value conversion met and quote wrote (`solve_to`,
    `solve_to_spine`; 7,319, 7,017 of them an unknown alone against the
    other side, `unify.rs`, `solved_with`): nothing. Conversion is
    untyped, and a pair carries no type, so the term is checked aside
    as before. 4,235 of the 7,017 are of an entry whose type is a sort.
  - the part a waiting walk gave (`fill_unknown`, 131): the part, where
    it was walked at the entry's type (all 131 on the base); where at
    another, its type is compared with the entry's as the rule of a part
    found where a type is asked compares them (`has_type_or_waits`: a
    type belongs to a marked sort by its class), and the answer is a
    `Fitted`, whose pairs the asker goes on from (`unify::fitted_at`).
    The walk's own comparison of the type it found is gone, and so is
    `Walk::type_` and the type `go_on` gave beside the part, both the
    part's type.
  - the restriction of an unknown to a new one of a shallower scope
    (quote's `restrict`, 167): the new entry, made at the same type.
  - a statement reserved in front (`settle_reserved`) and a binding
    decided late (`settle_late`), none on the base: the binding, whose
    type the entry was made at.
  - a proof of a hole (`give_typed` before): the part the kernel's
    driver checked.
  - the raise (`give_part`): the part or statement that typed the term;
    it makes its entry given.
  A claim of a type is `Showing::of_type`, which only the kernel can
  write; anyone may show nothing or a part, which only a rule makes.
- *A check that waits gives nothing.* Of the 7,319 values checked, 21
  wait on another open entry: 16 where the term's type is compared with
  the entry's, 5 inside the term's own walk, each on an entry other
  than the one given, and each entry's type a `type` applied. Of the
  two forms the brief offered, the value is not given until what its
  check waits on is: `give_entry` answers `Refusal::Stuck(on)`, which
  quote's caller reads as `Escape::Waits(on)`, so the pair waits on
  that entry and is asked again once it is solved, as any pair whose
  solution cannot be written yet. The other form, giving the value and
  answering the pairs beside, cannot be had from a check asked aside:
  its pairs are values of the check given up, which no value may
  leave (`Leaves`), and keeping the check would keep its logs, which
  made 18 programs say more before. The note before said answering a
  wait left blocks unfrozen; that was because the trial of the writing
  was kept before the value was given. Now the value is given inside
  the trial that wrote it, and a wait gives up both, so what quote
  solved on the way (its restrictions) goes back too. No program
  changed what it says, and the base freezes every block. A block
  frozen with such a pair open is none: the pair waits on an entry as
  any pair does, and an entry still open where the definition ends is
  "cannot infer" (LUS9003 before the freeze, as before).
- *The cost.* Unchanged: 22.12 to 22.14 G, 44.7 to 45.9 MB. The checks
  of the 7,319 values nothing showed are 0.46 G (2.1 %; 21.66 G with
  them skipped), about 66 thousand instructions each; what is shown
  now (298) was a few percent of that. The check is a walk of the term
  by the kernel's driver; a pair with the type it was compared at would
  let a value conversion met be shown, but conversion is untyped, and
  giving it types is no part of this wave.

**Done: the entries given are told.** `Writes::now_solved` is gone, and
so is the kernel's `solve_unknown`, which was `give_entry` and the tell.
The check keeps each entry given since the driver last took them, in
the order given (`Check::take_given`); the checkpoint names the list, so
an attempt given up takes back what it gave before the driver took it,
and the elaborator's trail what it woke after. The elaborator's queue
of steps woken (`ready`) is read only through functions over the check
that take the list first (`unknowns::told`, `woken_so_far`,
`next_ready`, `clear_ready`), and an attempt takes it before it marks,
so what was given before an attempt wakes outside it; the methods of
`Unknowns` that read the queue are private, so no reader can skip the
list. A step that links itself to an unknown given and not yet told is
woken with the rest, where before it would have hung on a list already
moved; no pair waits on an unknown solved (`Check::waiting_on`), so
none did. No program changed what it says; nothing in the cost moves.

**Done: the kinds are the check's.** `Run::kind_found`,
`Run::kind_stands` and `Run::kind_waits` are gone. The kind found is
the builder's, written through the writer (`Writing::find_kind`, which
`Writer` no longer offers anyone else), and whether it is final is the
row's (`Entry::Kind { last }`): one place each. The rules read and say
a kind through the check (`Check::kind_standing`, `kind_stands`, and
`kind_now`, the one read of a kind, moved from `State::kind`, which read
`Run`). A kind said is told as an entry given (`take_given`), and
written back by the checkpoint, which keeps what each stood for while
an attempt is open; the elaborator's `kinds_least` and `Undo::Kind` are
gone. A question of a kind that waits is kept on the check with the
entry it waits on and the refinement it was asked under
(`Check::take_kinds_waiting`, `KindWaits`); the elaborator makes it a
step where it takes what the kernel told (`unknowns::told`), questions
first, then the entries given, so a question kept before its entry was
given wakes with it. Every reader of the steps goes through `told`
(`unknowns::steps` for the end of a definition). The refinement kept is
the check's (`Check::refinement`), where the elaborator's step held its
own `refined`, which is a copy of the check's that `sync_refinement`
keeps (see beside the task). No program changed what it says.

**Done: what a reserved statement gave is the check's.**
`Run::reserved_decided` is gone, and so are the elaborator's log of
verdicts (`Logs::reserved`) and its walk over them (`front::decided`).
The verdict of a statement reserved in front is given to the kernel
where the statement is settled (`settle_reserved`), so the check keeps
it beside the value of the statement's entry, and taken back with that
value (`Entries::verdicts`). The walk over what a verdict leaned on is
the kernel's (`Check::leaned_decided`), asked by the rules with the
members as the block in work states them, by `settle_late` with the
members as the end of the block found them (it takes the members'
answer, no longer one for a `Leaned`), and by the elaborator for the
leans told at the end of the block. The footprint moved by 2 to 4 MB
in two runs where the instructions did not; the map holds a few
entries a block, so that is the spread of a run, as the table shows
before.

## Step 7

**Done.** Of `Run` only `type Unknown` is left, which step 8 removes,
and `Writes` is gone.

- *The trial of the writer is the kernel's.* Quote, the proof of a hole
  and the check of a value given try what they write under
  `Check::tentative`, the checkpoint and where the writer stood, given
  up together.
- *A value stated that waits is a pair the check keeps.* `stated_value`
  makes the entry written in the place of a value it cannot write yet,
  and keeps the entry, its value, the value stated, the entry the
  quote waited on and the refinement (`StatedWaits`,
  `Check::take_stated_waiting`). `unknowns::told` links it as a
  comparison that waits on that entry, as it links a question of a kind.
  No program changed what it says. Before, the elaborator asked the fit
  at once: over the programs it did so 1,034 times (once on the base)
  and every one was stuck, so linking the pair to the entry the quote
  waited on, rather than asking it, moves nothing that was ever asked.
- *The block in work is the check's* (`Check::work`, `typed.rs`). The
  kind of unknown names it (`Unknowns::Work`, `run.rs`): `Frozen` for
  `Never`, a frozen block that notes each read where it holds the
  oracle's tries, and `Writer` for the writer's `Unknown`. `Writing` and
  `Importing` are one sealed trait, `Work`, implemented by the two;
  `Reads`, `Reading` and the generic `Admission<T>` are gone, and the
  check's own field of tries is read off the work. A rule writes a
  stated value back by asking the check (`Check::write_back`), which
  answers through the kind of unknown (`Unknowns::written_back`). The
  writer's functions rest on `R: Run<'s, Unknown = Unknown>`. The
  elaborator reaches the writer through the check (`writer`,
  `writer_mut`, and `run_and_writer` where it needs both at once), and
  `Elaboration`'s methods that read it (`start`, `standing`, `import`)
  are functions over the check or take what they read.
- *Freezing is the check's.* `Check::freeze` ends the check, freezes the
  block in work and refuses an entry still open (`NotFrozen::Open`). It
  is the one way the writer leaves a check: `Check::finish` is the
  kernel's own, and the writer's `freeze_apart` and `freeze_with_sites`
  are gone. A block that failed gives up what it left open first
  (`Check::give_up_open`), since no term it keeps holds one, and freezes
  its names as before. The elaborator's guard before `finish` is gone.

**What step 7 settled that the note had not.**

- *`Writing` stays a trait while the parameter does.* The note asked for
  an enum of the two ways a node is written, matched once where a rule
  writes. While the type of unknowns is a parameter, the writer's arm of
  such an enum gives `Unknown` where the rule holds `R::Unknown`, which
  is `Never` for the kernel, so the arm would be unreachable only by a
  test at run time or a witness carried through every match. A sealed
  trait whose type the kind of unknown names keeps "the kernel reaches
  no builder" by type. Step 8, with one type of unknown, makes `Work` the
  enum `Frozen | Writer` and `Unknowns` goes with `Never`;
  `Unknowns::written_back` is then the one match on the work.
- *Which of the two the brief offered for freezing.* A frozen block made
  only from a check with no open entry cannot be said by a type, since
  whether an entry is open is a count the walk changes; what the types
  say is that the writer leaves a check only through `freeze`, and
  `freeze` refuses at run time. A whole block with an entry open is a
  fault of the compiler, and its freeze now gives no block, as any other
  freeze that fails does; before, it froze its names. No program reaches
  it.
- *A block that said an error does not stand* is now read before the
  freeze, so that the freeze knows whether to give up what is open; the
  test was over the same diagnostics after it.

**What step 7 left of `Run`**, the type of unknowns, step 8 removed.

## Step 8

**Done**, on `refactor/kernel-not-generic`. The kernel is not generic
over who runs it: `Run`, `Unknowns`, the parameter of `Check`, its field
`run` with `run`, `run_mut` and `run_and_writer`, the trait `Work`, and
the parameter of unknowns of every type of the kernel are gone. A value,
a part, a refusal and a step each have one type, whose unknown is
`luminus_terms::Unknown`.

**Who holds whom: side by side, as recommended.** `elaborate` owns the
check and the elaboration and lends both to the walk (`Ck`, two
borrows); a function of the elaborator is given both, a function of the
kernel the check alone, through `Deref`. The elaborator reaches its own
state one way, the field `elaboration` (about a thousand places that
said `run()` or `run_mut()`), and both at once by the two fields.

- *What the precedents hold, read in their sources.* Lean 4:
  `MetaM := ReaderT Context $ StateRefT State CoreM` and
  `CoreM := ReaderT Context <| StateRefT State (EIO Exception)`, whose
  `State` holds the `Environment`; the kernel works on an environment
  and a declaration and calls nothing of `MetaM`; a bracket is the
  elaborator's (`withNewMCtxDepthImp`: `try x finally modify ...`), and
  a checkpoint a plain pair (`saveState`, `SavedState.restore`)
  (`src/Lean/Meta/Basic.lean`, `src/Lean/CoreM.lean`). Idris 2:
  `Core t` is `IO (Either Error t)`, and each state is a labelled `Ref`
  a function takes as an argument; `wrapRef` saves a `Ref` and puts it
  back on both paths (`src/Core/Core.idr`). Agda: one `TCState`, whose
  stores of metas are part of it (`stOpenMetaStore` in
  `PostScopeState`), under one monad (`Agda/TypeChecking/Monad/Base.hs`).
- *What was taken.* The two states side by side, as Idris's `Ref`s and
  Lean's layers; the kernel given its own state alone, as Lean's kernel
  is given an environment; and a bracket closed by whoever runs code
  inside it, as Lean's `finally` and Idris's `wrapRef`.
- *What differs.* Lean's elaborator has rules of its own (`Meta`) and
  needs no bracket of the kernel's; ours runs the kernel's rules, so the
  kernel opens a bracket and the elaborator runs its code between the
  two ends. A Rust error is an answer, so the end takes it.
- *Why two borrows and not an owned pair.* One place still hands the
  kernel code of the elaborator: the facts of a judgment, asked as its
  walk reaches each part (below). The kernel hands that code the check
  alone, and the elaborator lends it the elaboration beside; an owned
  pair could not be made again from the two. Once that goes, an owned
  pair would do, and changes no call site but the lifetimes.
- *What would have shown it wrong*, a place where the kernel needs the
  driver's state inside one borrow of the check: that place is the
  facts of a judgment, and it holds no borrow of the check across the
  elaborator's state, so side by side holds.

**What each closure became.** The kernel runs no code of its driver.
Each function that ran a closure of the driver is a bracket: a begin
that gives a mark, and an end that takes the mark and what the code
between answered.

| Closure | Became |
|---|---|
| `walked`, `walked_apart` | `part_begins`, `part_apart_begins`, `part_ends` |
| `aside` | `aside_begins`, `aside_ends` |
| `computed` | `computed_begins`, `computed_ends` |
| `definition_walked` | `definition_walk_begins`, `definition_walk_ends` |
| `given_to_name` | `given_to_name_begins`, `given_to_name_ends` |
| `resume` | `resume_begins`, `resume_ends` |
| `at_last` | `at_last_begins`, `at_last_ends` |
| `as_asked` | `as_asked_begins`, `as_asked_ends` |
| `answered` | `answered_begins`, `answered_ends` |
| `nested` | no function of the kernel: it lends the stack its walks grow (`Check::stack`), and the elaborator runs `deeper` on it, so one bound holds over both |
| `goal_head` | a step its driver advances (`goal_reading`, `goal_read`) |
| `defaults_no_call_finds` | data: the binders no rule finds, with their types, which the elaborator asks its stages of after |
| `leaned_decided`, `settle_late` | data: the members as the end of the block found them (`leaned_decided_as`) |
| `keep_met` | data: the first unknown made (`keep_met_made_before`) |
| `freeze` | data: each group to set apart with its block, and which were set apart answered |

None was needed as a closure: each ran the driver's code at one place,
and none read it in the middle of a rule. The kernel's own driver keeps
a closure of its own for `walked` and `answered`, which runs kernel
code. The elaborator runs its code inside each bracket by a method of
`Ck` of the old name, the one place it opens and closes it.

**What a mark does on the path that fails.** The end takes what the
code answered, `Err` included, so a failure is closed as a success is,
in the kernel. A `?` between the two ends skips the end: the brackets
are one stack on the count (`Bracket`), the statement in front among
them, and one left open where the member is settled is refused in every
build (`Wrong::LeftOpen`, which was `FrontOpen`). The checkpoint takes
back the brackets opened since, so an attempt given up after a `?`
inside it leaves none. A mark is not `Copy` and only its own end takes
it, so a bracket is closed once and by its own kind; one closed out of
turn closes nothing and leaves the stack open, so the member is
refused. So `in_front` was not a case apart: it is one of ten, and what
it did is what each does (`tests/kernel.rs`,
`a_bracket_left_open_is_a_fault_of_the_driver`).

**What the types and the structure now refuse.**

- *A rule that asks whoever runs it.* `Check` names no type of its
  driver, so no rule can; before, `R` was a parameter a method could be
  added to.
- *A function of the kernel that runs code of its driver.* No public
  function of the kernel takes code but those listed with their reason
  (`luminus_cli/tests/structure.rs`, `HANDED_CODE`); a new one fails.
- *A bracket closed twice, closed by another's end, or left open
  unseen.* By the marks' types, and by `LeftOpen` in every build.
- *The kernel reading the elaborator's state in a rule.* The check holds
  none: `run()` is gone.
- *A rule reaching the writer but through the work.* The rules name the
  writer only as the arm of `Work` (`structure.rs`), whose methods are
  the one door.

**The guard of the kernel that admits.** It meets no open entry because
its work is a frozen block, whose forms read `Never` where an unknown
would stand (`luminus_terms`, `Read for Block`), widened to `Unknown` at
the one place the work is read, and because only the writer makes an
entry, reached through the work, whose frozen arm makes none. A refusal
that waits in its walk leaves the block not shown typed
(`check_members`, `Malformed`). A type can carry it only with a
parameter on what holds the context, the check: that is the generic
check again, so none does. What is lost by type is a value of the
admission and a value of the elaborator being two types; nothing of the
kernel converted one to the other.

**What step 8 settled that the note had not.**

- *The node of a rule is one type.* `Fresh` was already a node to write
  or the term read; the frozen block's node was the second of the two.
- *The steps of the rules lost their lifetime* where they held it only
  for the run, and the traits of a rule as a value (`Parts`, `GoesOn`,
  `Closing`, `SplitKind`) take it on the methods that read the check.
- *A walk woken is taken up in a loop.* See "Beside the task".

**What is left.** Taken up under "The walk of a judgment".

**Costs.** 21.07 G instructions and 42.3 to 43.6 MB on the base, from
about 21.2 G and 44 MB: nothing a run of one binary does not move.

## The walk of a judgment

**Done**, on `refactor/judgment-steps`. `judge_type` takes no code: the
facts are data, and a premise it cannot answer it hands back.

**What it is now, and why not one more rule as a value.** The rules
became values one at a time because each asks its parts in an order of
its own and the recursion is its driver's, the walk of the source. The
walk of a judgment asks inside a recursion of its own: `walk.rs`'s one
driver of every property, the class and the rest, which nests through
the parts of a type, the branches of a `match` and the comparisons that
tell a `type` met again. To stop it at a question and take it up where
it stood, that driver would keep its whole stack as data, for every
property: what the rules never needed, since none of them recurses. So
it is not one more of those values, and it needs nothing they lack,
because its two questions are no questions to the driver:

- *A fact at a part.* The facts are data (`JudgedFacts`, `Fact`), in
  order: the kernel's, the types of the hypotheses of a decided term or
  the facts among the locals a lambda captures with; the elaborator's,
  those of the scope, of each judgment's head in the order of `JUDGED`.
  The walk compares each with the part, the one reader
  (`fact_answering`). A fact over parameters, a function type to a
  judgment, the elaborator matched by making holes for its binders and
  fitting; the kernel matches it as it matches a rule's left side
  (`over_answers`, `matched`): a binder standing alone in the result is
  given what stands at its place in the part, a mention of one former
  and a call of one variable are matched argument by argument, and the
  fact at the values found is then checked to prove the judgment of a
  part that converts. The match only proposes. The walk says what it
  read, in order (`FactRead`), and the elaborator writes the instance of
  each fact used from that.
- *A premise that is no judgment*, as `0 < size(T)`: a search, which no
  data can answer before the walk. The walk is one conjunction that
  stops at its first part that fails, so a premise taken to hold and
  searched after changes nothing but when: the elaborator's walk owes
  it (`Premises::Owed`, `FactRead::Owed`) and goes on, and the
  elaborator searches each owed in the order read, a part of the goal
  (`Goal::named_part`); the first that fails fails the judgment at the
  part it would have stopped the walk at, before anything the walk found
  after it. While two answers are compared to tell a `type` met again
  (`walk.rs`, `final_answer`), a premise makes the answer not final, in
  both walks (`Walking::owed`), so the `type` is read again rather than
  a premise searched for a comparison.

**What the kernel that admits does at such a premise.** Before and
after the same: it answers it by a fact among the hypotheses of the
decided term, and fails it where none does (`Premises::Fail`). The two
walks differ only there, and in comparing they do the same. The
elaborator writes each premise it proved as a hypothesis of the term,
in the order read, so the kernel's walk answers it from that.

**A premise that waits.** A search that waits on an unknown answers
`Waits`, and the goal is asked again whole once the unknown is solved,
as every decider's: the judgment starts again, as before. It no longer
stops the walk: the walk ends, and only the search of what it owes
waits. Keeping the walk's answer and its owed premises across that wait
would be a memo of the decider's; none keeps one, and a judgment's walk
is one visit of each part.

**`HANDED_CODE`, and why each entry is or is not a call up.**

- `Kernel::admit`, `admit_trying` and `admit_shape` take whoever finds
  the ranks (`Ranks`): the one call up, asked as each fact about levels
  comes, since its answer steers the walk where a rule asks whether two
  mentions are one. It reads only the facts it is handed by a shared
  reference, holds nothing of whoever runs the rules, and is trusted for
  nothing: every fact is checked against the ranks the block states at
  the end. The test now scans for it, which it did not.
- `rule_stands` takes the proposer's two orders. It is the proposer's
  own search, in `writer/`, which `Kernel::admit` never runs: no call
  up, since nothing of the kernel's verdict asks it, but code handed to
  a function of the kernel crate, so it is listed.
- The visitors of the facts and the levels (`Facts::kept`, `linked`,
  `twin`, `read`, `level.rs`, `read_whole`, `leaving`) were no calls up:
  whoever finds the ranks called down into them, and they handed each
  edge to a sink. Listed, they blurred what the list is for, so they
  give the edges as data now and are not listed.

**The round's sentence.** The kernel answers and never calls whoever
runs it, with one exception: whoever finds the ranks, for the reason
above, which no data given before the walk can replace.

**Costs.** 21.05 to 21.06 G instructions and 45.0 to 49.3 MB on the
base, from 21.07 G and 42.3 to 43.6 MB after step 8: nothing a run of one
binary does not move. The oracle makes 423,644 mutants, as the stage
does with the operators of unit 11c.

**What step 8 left that this did not take.**

- *A read that waits as a type*: a read of the value of an open entry
  answers `Refusal::Stuck` as before.
- *`Ck`* is no whole word; 1,183 places name it. The name is
  `Elaborator`: the elaborator at work, the check and the elaboration
  side by side. It is one mechanical commit, every place of the crate at
  once, best made on the stage between two units, when no branch holds
  the elaborator: after units 49 and 50 land and before the next starts.

## Beside the task

- *A walk woken was taken up a level of the stack deeper for each.*
  `walk::take_up` ended by draining what it woke, which took up the next
  walk inside it, so a `match` of five hundred branches each woken by
  the one before held five hundred levels. On a stack that may not grow
  (`tests/elaborator.rs`, `a_long_body_and_a_wide_match_are_counted_in_what_is_written`)
  the walk of step 7 took about 0.95 MB of the megabyte it has, a level
  1,536 bytes; with step 8 a level is 1,632 and the test passed its
  bound. The drain is now one loop (`unify::drain_since`, which goes on
  from the first woken once a walk is taken up, as the drain inside it
  did), so the depth no longer follows the steps: the same steps in the
  same order, and no program says anything else.
- *Freezing took a closure* that looked a group up among the shapes the
  elaborator had admitted; it takes the shapes as data.
- *A doc comment of no field.* `Elaboration` had two lines of a doc
  comment whose field was gone, which read as the start of the next
  field's; removed.
- *A record parted once from an elaboration.* One run of the programs
  in four said `FAILED a record that held parts from its elaboration`
  (`modules/shapes`, `app.right`: read 1 is whether a shape has levels
  in the record and the part `Type` of its member 0 in the
  elaboration); eight runs of that program alone did not. Every check of
  the run, tunings among them, shares one store of records, so which
  tuning wrote the record first is a race, and two tunings read in
  another order. For the session of the records.
- *The records of a block cost 0.85 G on the base.* The merge of
  `23ae4c15` alone moves one check of the base from 22.12 to 22.14 G to
  22.95 to 23.09 G. Not read further here: the session of the records
  is the one to say what in the notes of a read it is.
- *The check of a value is 66 thousand instructions.* The checks of the
  7,319 values nothing showed are 0.46 G on the base. Each is a walk of
  a term written by quote, under a checkpoint; skipping the walk and
  keeping the checkpoint costs nothing measurable. The terms are small,
  so the walk itself is what to count next, if the cost is to come down
  without giving a pair a type.

## What the next step needs

Steps 1 to 8 are done, and the walk of a judgment after them; step 9,
the text, is done for what each changed: `compiler/CLAUDE.md`,
`architecture.md` (Who runs the rules), the guides of the kernel and of
the elaborator, and the headers. The kernel answers and calls no one
but whoever finds the ranks ("The walk of a judgment", The round's
sentence). What is left of the wave is a read that waits as a type, and
the name of `Ck`.
