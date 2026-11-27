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
| step 2 | 21.71 to 21.77 G | 45.3 to 46.2 MB |
| step 3, with step 6 | 21.78 to 21.82 G | 45.2 to 46.3 MB |
| the imports (of step 7) | 21.82 to 21.85 G | 46.6 to 46.9 MB |
| the ranks merged, and step 4's stated mentions | 21.61 to 21.64 G | 44.2 to 44.9 MB |
| step 4 | 21.60 to 21.65 G | 42.5 to 46.1 MB |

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

## What the next step needs

Step 4 is done. Step 5 is next.
