# The mutable state of the compiler

Who owns each field of the structs that hold state, who writes it, and
which public fields can break an invariant. Taken at `5720a014a`. It
decides nothing: it lists options for a later step. The counts come
from `state.py` beside this file (the first line of that script says
how to run it).

## Bottom line

- The layers are closed now. On 29 November `Check` had 30 fields and
  one of them was written from 51 modules. `b232ce183` split it into one
  struct for each layer. Every field of every layer is private or
  `pub(crate)`, so no crate writes a field of another crate's layer. In
  the rules, each layer field is written from 1 to 3 files of its own
  crate. `Memos` was split by owner (`d86f3723c`) into
  `ConversionMemos`, `CountMemos` and `TypingMemos`.
- The spread is now inside crates, and it sits in four structs:
  `Count` (46 fields, of the log, of the replay and of the walk's
  position, written from 8 files), `Region` of `luminus_values` (42
  fields of at least five owners), conversion's `Walking`, and the
  checker's `Checker`, whose two fields are `pub` and are borrowed
  mutably at 57 sites in 22 files of 5 crates.
- The live kind of defect here is the **message**: a field one function
  sets for another to read later. The two largest are both in the rules.
  - `Count::place` is set by hand 28 times in 7 files of `luminus_rules_use_count`,
    just before `fault()` reads it as the place to blame. A parameter
    would say the same thing.
  - Conversion's `walking.leaned`, `walking.unwhole` and `walking.owed`
    tell the keeper of a memo what an answer rested on. They are set by
    readers in 5 files. Two fix commits each added a write a reader had
    forgotten (`07ee70362`, `3d83c708b`). That is the "memo that
    outlived what it read" class, and the faults file had 8 rows of it.
- Public fields. My scan finds 211 public structs with named public
  fields, 794 fields in all (the inventory counted 220 and 802; see the
  method section for why). Of these, 38 are named in no other crate:
  their `pub` reaches nothing that `pub(crate)` would not. The other 173
  are named outside their crate, and the scan sees 100 of them written
  from outside.
- I read 45 of them. 4 hold an invariant that a write from outside can
  break, and I show a writer for each: `Problem`, the askers' `Head`,
  `Checker` and `Form`. 11 hold one that only their own crate writes
  today. 2 are guarded at run time. 28 are plain data and are right to
  be open: records, proposals the rules check, budgets and switches.
- The history behind these options is thin. No fix commit names
  `Count::place`, `reading_role` or `Problem`. The record that is
  strong is for values handed out whose type now carries what they may
  do: `6759a5070` (a `Telescope` copied, its frame given twice),
  `46bacb6a4` (`Subject` given private fields), `a233c4c2d` (`Began`
  no longer `Copy`), `8eaaf19a8` (a step holds its attempt). Those
  four were fixed by a type, not by privacy alone.

- Elsewhere: rustc's inference tables are private to their crate and
  written only through a view that pairs them with one undo log; Idris
  2 confines writes by a capability in the signature. Both options 1
  and 4 below follow a pattern read in Gundry, McBride and McKinna's
  "Type inference in context": a property of an answer is returned
  with it, and a change is a value the owner applies.

## How this was made, and how it can be wrong

**What I read:** `CLAUDE.md` at the root and under `compiler/`;
`architecture.md`, from the start through The checker; the bottom
line, the method section and rules 5, 13 and 31–34 of `conventions.md`;
the definitions and doc comments of every struct in the tables below;
the code around each write I quote; and the bodies of the fix commits I
name.

**What I scanned** (`state.py`): every `.rs` file under
`compiler/crates/*/src`, with comments, strings and `#[cfg(test)]`
modules blanked out. The scan parses each struct with named fields.
Then, for each field, it finds `.name` not followed by `(` within the
scope its visibility allows:

- a private field: its file and the files of its child modules;
- a `pub(crate)` field: its crate;
- a `pub` field: its crate and every crate that depends on it, read
  from the manifests.

It sorts each use into one of five kinds:

- **set**: `.f =` or `.f op=`;
- **lend**: `&mut ….f`, or inside `mem::replace`, `take` or `swap`;
- **mutate**: a mutating method of the standard library called on `.f`;
- **call**: any other method called on `.f`;
- **read**: anything else.

A **write** is a set, a lend or a mutate. The function a use sits in is
found by its braces.

**How the counts can be wrong:**

- **The same name on two types.** `x.place = …` is credited to every
  struct in scope that has a field `place`. The tables give "twins": the
  number of other structs in the scope with a field of that name. Where
  twins > 0, the scanned count is an upper bound. `Count::place` has 27
  twins across the crates above it. Its 28 writes inside `luminus_rules_use_count`
  I checked one by one; the rest I did not.
- **`Deref`.** `check.below.state` in `luminus_checker` reaches
  `Checker::state` through four layers. The scan credits it because the
  name matches, not because it follows the chain. A local variable or a
  field of another type with the same name is credited the same way.
- **Calls.** A method of the field's own type that takes `&mut self`
  (`self.count.log(…)`) is counted as a call, not a write. So writes
  through an owner's methods are undercounted. That is the right
  direction for "writes that bypass the owner", but it means the write
  columns are not a full count of who changes the field.
- **Reach.** "Named outside" means another crate's code names the
  struct as a word. It skips `Enum::Name` paths and calls of a function
  of the same name. A struct can be reached without being named (as
  the return of a method, used through inference), so 38 "named
  nowhere" is an upper bound on structs that are `pub` in name only.
- **211, not 220.** I count structs with named fields, outside test
  modules. A tuple struct with a `pub` field is not counted. The
  inventory's scan counted those, which explains most of the gap.

Every column marked *scanned* is the script's output. A column marked
*read* is my reading of the code. The other session's tool, which
resolves names, will check the scanned columns exactly.

## What became of the 29 November findings

| Then | Now | Commit |
|---|---|---|
| `Check`: 30 fields, 29 visible to the whole crate, one written from 51 modules | Six layers, one struct per crate (`Work`, `Converting`, `Counting`, `Typing`, `Writing`, `Check`). `Check` keeps 2 fields. No layer field is visible outside its crate. | `b232ce183`, `a328afb84`, `e896e66a8`, `c34d33769`, `16c12e0cc` |
| `Memos`: 13 tables of at least six owners | `ConversionMemos` (11), `CountMemos` (3), `TypingMemos` (4), each in the crate that owns its tables. The answers of evaluation stay in `Region` (`through`, `stuck`, `mentions`, `suspended`). | `d86f3723c` |
| Six answers passed through mutable fields | I did not find the measure's list in git. Below are the messages that stand today. | — |
| The checker's one state | Five layers (`Checker`, `Asking`, `Searching`, `Tokens`, `Walking`), each a crate, each with fields private to it | `fad88187a`, `5d7de05b7` … `e45dd1a48` |

## 1. The structs of state

### Their sizes, and how spread their writers are

*Scanned*, except the owner, which is *read*. "Files" is the number of
files that write any field of the struct. Counts in parentheses are
inflated by twins.

| Struct | Crate | Fields (private / crate / pub) | Files writing | Owner |
|---|---|---|---|---|
| `Work` | work | 10 (5 / 5 / 0) | 2 | `layer.rs` |
| `Converting` | conversion | 7 (2 / 5 / 0) | 4 | `layer.rs` |
| `Counting` | count | 5 (2 / 3 / 0) | 4 | `layer.rs` |
| `Typing` | typing | 10 (2 / 8 / 0) | 6 | `layer.rs` |
| `Check` | rules | 2 (1 / 1 / 0) | 2 | `check.rs` |
| `Checker` | checker_state | 2 (0 / 0 / 2) | 28 in 5 crates | none: two halves lent apart |
| `CheckerState` | checker_state | 34 (11 / 23 / 0) | 1 per field | `checker.rs` |
| `Asking` | checker_asking | 5 (1 / 4 / 0) | 2 | `layer.rs` |
| `Searching` | checker_search | 5 (1 / 4 / 0) | 2 | `layer.rs` |
| `Tokens` | checker_tokens | 8 (2 / 6 / 0) | 2 | `layer.rs` |
| `Walking` (walk) | checker | 13 (2 / 11 / 0) | 15 (39 lends of `below`) | `layer.rs` |
| `StatementWalk` | checker | 12 (7 / 5 / 0) | 5 | `layer.rs` |
| `Count` | count | 46 (12 / 1 / 33) | 8 | `log.rs`, `replay.rs` and the walk's position: three |
| `Walking` (conversion) | conversion | 7 (0 / 0 / 7) | 7 | `walk.rs`, but written by the readers |
| `Region` | values | 42 (11 / 31 / 0) | 5 | at least five (below) |
| `State` | values | 13 (7 / 6 / 0) | 2 | `evaluate.rs` |
| `Entries` | work | 9 (1 / 0 / 8) | 2 | `entries.rs` |
| `Recursion` | typing | 21 (1 / 20 / 0) | 3 | `termination.rs` |
| `ConversionMemos` | conversion | 11 (0 / 0 / 11) | 4 | `memos.rs` |
| `CountMemos`, `TypingMemos` | count, typing | 3, 4 | 1 each | `memos.rs` |
| `Unknowns` | checker_state | 10 (10 / 0 / 0) | 1 | `unknowns.rs` |
| `Owing` (typing) | typing | 4 (4 / 0 / 0) | 1 | `owed.rs` |
| `Ended` (rules) | rules | 8 (6 / 2 / 0) | 2 | `ends.rs` |

`Count`, `Entries`, `ConversionMemos` and conversion's `Walking` have
`pub` fields, but no other crate names them. Each is held in a
`pub(crate)` field of its layer, and no method returns a reference to
one. So their `pub` is crate-wide in effect.

### The fields, layer by layer

Each row is one field. "Writes" is *scanned*: number of functions /
number of files. "Kind" and "a wrong write breaks" are *read*. The
kinds are:

- **table**: a table that only grows (and that an attempt takes back);
- **setting**: a setting for the extent of a walk, set and put back;
- **message**: set by one function for another to read later;
- **cache**: a cache of something that can be derived;
- **mark**: a counter or a mark;
- **fixed**: made with the check and never changed.

"Via setting" means a write that goes through `field_setting!` or
`setting::with`.

**`Work`** (`luminus_rules_block_in_work/src/layer.rs`). Every write is in
`layer.rs`, or in `entries.rs` and `evaluate.rs` through their owners'
methods.

| Field | Writes | Kind | A wrong write breaks |
|---|---|---|---|
| `work` | 1/1 | table (the block in work) | every node written |
| `state` | 3/2 | table (the region) | every value |
| `limits` | 2/1 | setting (`within`) | nothing a limit could accept: it only refuses |
| `entries` | 1/1 | table | the unknowns |
| `serials` | 0 (methods) | mark | what an attempt given up refuses |
| `standing` | 1/1 | setting (`Check::at`) | the spot a walk taken up blames |
| `sites_made` | 1/1 | table | the sites the checker reads back |
| `in_force` | 0 | fixed | — |
| `rows_asked` | 2/1 | message: a log the driver drains (`take_rows_asked`) | a row stated and never checked |
| `identity` | 0 | fixed | — |

**`Converting`** (`luminus_rules_conversion/src/layer.rs`)

| Field | Writes | Kind | A wrong write breaks |
|---|---|---|---|
| `conversion_memos` | 8/2 | cache | an answer kept past what it read |
| `comparisons` | 3/2 | table (stacks in work) | a comparison nested past its bound |
| `comparing` | 5/3 | setting, put back by hand (`convert.rs:986/996`, `1101/1203`) | what a turn of a comparison reads as its outer one |
| `walking` | 3/2 (7 writes) | setting and message (below) | see conversion's `Walking` |
| `keeping` | 1/1 | table (the facts of levels) | the ranks |
| `levels_refused` | 2/2 | mark | whether a level was refused since a mark |

**`Counting`** (`luminus_rules_use_count/src/layer.rs`)

| Field | Writes | Kind | A wrong write breaks |
|---|---|---|---|
| `count` | 27/3 | table (the log) and message (`place`) | the count of uses |
| `count_memos` | 1/1 | cache | — |
| `leans_at` | 3/1 | table | — |
| `replaced` | 2/2 | mark, sticky (`mark_replaced`, `bracket_closes`) | a check swapped in a bracket that still ends a statement |

**`Typing`** (`luminus_rules_typing/src/layer.rs`)

| Field | Writes | Kind | A wrong write breaks |
|---|---|---|---|
| `typing_memos` | 2/2 | cache | — |
| `recursion` | 12/3 | table (the termination logs), and `callee` a setting | termination |
| `owing` | 4/2 | table (rows owed) | a comparison owed and never asked |
| `field_levels` | 1/1 | message: `binders.rs:569` writes it, `declarations.rs:711` reads it by the term | the levels a declaration states |
| `reading_back` | 2/1 | setting, put back by hand (`entries.rs:573/587`, `601/609`) | — |
| `judging` | 3/2 | mark of the protocol: a `Formed` not judged yet. `ends.rs:411` refuses a statement with one. | a `type` whose class is never asked |
| `formers_owed` | 2/2 | table taken where the block ends | — |
| `declaration_refused` | 2/1 | message to the block's end. On purpose: the rules do not trust the driver to hand the refusal back. | — |
| `checkpoints` | 1/1 | table (marks) | — |

**`Check`**: `ended` (3/2), a table of what the statements logged.

**`Checker`** (`luminus_checker_state/src/checker.rs:109`). See part
2: its two fields are `pub`.

| Field | Writes | Kind | A wrong write breaks |
|---|---|---|---|
| `rules` | 11 fns / 4 files / 2 crates (all lends) | the check | an `ErrorsSaid` of another check, which `admit` refuses at run time |
| `state` | 64 fns / 28 files / 5 crates (76 lends, 0 sets) | the checker's state, lent apart from the check | the same |

Almost every write is `let run = &mut check.below.state;`. That is a
split borrow, so that methods of `CheckerState` can be called while
the rules are held. `state_and_rules()` already gives both halves.

**`CheckerState`** (`checker.rs:791`). Every write is in one file,
`checker.rs`, or in the file of the module named in the doc comment.

| Field | Writes | Kind | A wrong write breaks |
|---|---|---|---|
| `decided`, `statements`, `names`, `program` | 0 | fixed | — |
| `statement`, `statement_index` | 4/1, 2/1 | setting for each statement (`start_statement`) | where every error is placed |
| `surroundings` / `surrounding` | 1/1, 7/1 | table of versions / setting (`Surroundings`) | what an unknown was made under |
| `roles_read`, `roles_in_work`, `instances_in_work`, `instances_failed`, `numbers`, `places` | 1–2 / 1 each | table | what the block gives the file |
| `held` | 1/1 | cache ("changes no answer") | — |
| `own` | 2/1 | table, trailed | — |
| `own_types` | 3/1 | table. Its doc says "written through `declare_former` and `declare_constructor` alone", and only that comment keeps it. | the constructors read for a `type` |
| `admissions` | 0 | the run's table, borrowed | — |
| `errors_said` | 1/1 | mark (typed: `ErrorsSaid`) | admission of a block that said an error |
| `scope`, `binders`, `locals` | 3/1, 3/1, 2/1 | table of the scope | name resolution |
| `innermost`, `innermost_of` | 2/1, 4/1 | cache of `scope`, kept in step by hand | a name resolved to a binder that is gone |
| `changes` | 1/1 | table (the trail) | what an attempt takes back |
| `unknowns` | 1/1 | table | — |
| `logs` | 1/1 | table | — |
| `statement_facts` | 3/1 | setting for each statement | the budget and the attributes |
| `finishing` | 3/1 | setting ("set by `Finishing` alone", kept by `Setting`) | — |
| `check_asked` | 1/1 | setting (by `CheckAsked` alone) | — |
| `cycles`, `index`, `dependents` | 0, 3/1, 1/1 | table / cache of the log / cache of the scope | — |

**The checker's layers above.** Each has a `logs` (a table) and
`frames` (a stack of the parts in work), and marks its own fields
(`OwnFields`).

| Struct.field | Writes | Kind | Note |
|---|---|---|---|
| `Asking.heads` | 2/1 | table, trailed | its `Head` has `pub` fields: see part 2 |
| `Asking.premises` | 2/2 | table, trailed | — |
| `Searching.closing` | 2/1 | setting | — |
| `Searching.question_budget` | 3/2 | setting (a budget for the extent of a question) | only refuses |
| `Searching.conditions_asked` | 3/2 | table (a stack) | — |
| `Tokens.sequences_ended` | 2/1 | table of marks, by serial | a front settled twice |
| `Tokens.reservations_open` | 3/2 | table, trailed | — |
| `Tokens.unreached` | 3/1 | mark (the depth of dead code, incremented and decremented) | a call in dead code written as live |
| `Tokens.kept`, `Tokens.claims` | 4/1, 3/1 | table | — |
| `Walking.statements_made` | 1/1 | mark | — |
| `Walking.fields`, `shapes`, `local_members`, `meetings` | 1–3 files each | table | — |
| `Walking.closed` | 3/3 | table (a stack) | — |
| `Walking.reading_role` | 3/2 | setting **and** message back (below) | — |
| `Walking.statement_walk` | 2/1 | setting for each statement | — |
| `StatementWalk.defining` | 3/3 | setting for each definition, set in `definition.rs:1867` and `measure.rs:1779` | which member a `main` or a role reads |
| `StatementWalk.uses`, `name_places` | 5/3, 5/4 | cache of the statement, built on demand (`get_or_insert_with`) and dropped by hand (`measure.rs:1644-1645`) | a cache read against another statement |
| `StatementWalk.ends_at`, `signature_holes` | 4/3, 4/3 | table | — |
| the other seven | 0–4 / 1 | setting for each definition | — |

### The inner structs where the spread is

**`Count`** (`luminus_rules_use_count/src/log.rs:1103`): 46 fields. Grouped by
the files that write them (*scanned*, inside `luminus_rules_use_count` only):

- **The log**, written in `log.rs` alone: `stamps`, `stamped`,
  `records`, `before`, `owner`, `writing`, `nowhere`, `closed`,
  `taken_early`, `begans`, `lambdas`, `entries_stood`,
  `statics_at_value` and 11 more (24 in all). They are parallel arrays
  with one invariant: `events`, `stamps`, `next`, `before` and `owner`
  all have one entry for each event. `push_into` keeps that. But
  `replay.rs:717` takes `events` away whole (`mem::take`) while the
  engine reads, and puts it back by hand.
- **The replay's results**: `faults` (5 files), `reasons`, `engine`,
  `demanded`, `captures`, `new_values`, `next`. They are written in
  `log.rs` and in `replay.rs` and `replay/*.rs`.
- **The walk's position**: `place` (8 files), `definition`, `fronts`,
  `begun`, `subjects`, `built_at`, `whole_around`, `lambda`. They are
  written in `layer.rs`, `log.rs` and `replay.rs`.

**`Count::place` is a message.** `fault(kind, local, other)` reads
`self.count.place` (`log.rs:2192`). The replay sets the place by hand
before each fault, and often puts the old one back after:

```rust
check.count.place = at;                       // replay/runs.rs:147
check.fault(FaultKind::NothingToLookAt, None, None);
check.count.place = place;
```

That is 28 sets in 7 files for 30 calls of `fault`. Most of these
pairs are not in the inventory's 31 pairs: they are plain assignments,
not `let x = mem::replace(..)`. A `CountPlace` setting exists
(`layer.rs:42`), and 6 uses take it.

**Conversion's `Walking`** (`luminus_rules_conversion/src/walk.rs:194`):

- `inside`, `chosen` and `made` are stacks of the walk in work.
- `comparing` is a setting.
- `leaned`, `unwhole` and `owed` are messages from the readers to the
  memo keeper: "what this answer rested on". They are written in
  `kinds.rs:52,71`, `built.rs:83`, `class.rs:978`, `judgment.rs:1342`
  and `walk.rs`. They are read only where a walk ends (`walk.rs:678`,
  `1150`), to decide whether to keep the answer. Each is reset around a
  nested walk by `field_setting!` (`b26d8aa0c`), but a reader that
  forgets to set one makes an answer kept that should not be. Two fixes
  added such a write: `07ee70362` (`owed`) and `3d83c708b` (`unwhole`
  in `kind_owed`).
- A fourth channel says the same thing: the memo already records
  `reads_since(start)`, a `Stamp` of what the walk read.

**`Region`** (`luminus_values/src/value.rs:2137`): 42 fields, grouped by
the files that write them, which is roughly by owner:

- the node tables and collection (`value.rs`, `collect.rs`): 14;
- refinements and reading (`value.rs` alone): `refinements`,
  `in_force`, `refined_reads`, `latest_reading`, `met`, `dependent`,
  `passed` (7), plus the memos `through`, `stuck` and `mentions`;
- the tables of levels (`levels.rs`): 5;
- `reads` and `read_entries` (`reads.rs`): 2;
- suspensions and locals (`evaluate.rs`, `collect.rs`): 5.

That is the shape `Memos` had: one struct, several owners, all
`pub(crate)` to one crate of 12,600 lines.

### The messages

*Read.* These are fields one function sets for another to read later,
where a parameter or a returned value would say the same.

| Field | Set by | Read by | Could be |
|---|---|---|---|
| `Count::place` (luminus_rules_use_count) | 28 sets in 7 files | `fault`, `fault_of` and the faults' `place` | a `place` parameter of `fault` |
| conversion `Walking::{leaned, unwhole, owed}` | readers in 5 files | the end of a walk (`walk.rs:678`, `1150`) | part of the answer: "what it rests on", returned beside it, or folded into the reads the memo takes |
| `Walking::reading_role` (checker) | `expected_types.rs:136`, set and `.take()`n around `compared` by hand | `expression.rs:1446`, `expected_types.rs:290,304` (which also write `missing` back) | a setting for the role, and `missing` returned by the reading |
| `Typing::field_levels` | `binders.rs:569` | `declarations.rs:711`, by the term | carried by the `Typed` of the constructor's type, or by the step that asks the declaration |
| `Work::rows_asked` | the rules, as they ask | the driver, which drains it | a log by design: the driver must not be trusted to pass each row back |
| `Typing::declaration_refused` | `declaration_refuses` | the block's end | the same: a log by design, keep it |

The last two are logs on purpose (`architecture.md`, Who runs the
rules: the rules keep what they cannot trust the driver to return).
They should not become results.

## 2. The public fields

**Scanned.**

- Public structs with at least one public named field: **211**, with
  **794** public fields.
- **38** are named in no other crate. Their `pub` reaches nothing
  `pub(crate)` would not: for example `Count`, `Entries`,
  `ConversionMemos`, `Comparisons` and conversion's `Walking`.
- **173** are named in another crate (620 public fields).
- **100** of those have a public field written from outside their
  crate by the scan. Twins inflate this a lot (`place`, `type_`,
  `steps`, `rules`, `made`).
- **114** are made by a struct literal outside their crate.

**Read: 45 structs.** These are the 36 named outside with the most
outside writes by scan, plus `Count`, `Limits`, `Shortcuts`,
conversion's `Walking`, the askers' `Path`, `Offer`, `Stated`,
`TakenOver` and `Ended`. For each I read the definition and its doc,
and checked the scanned outside writes by hand where I give one.

### They hold an invariant, and a writer outside the owner is shown (4)

| Struct | The invariant | A writer outside the owner | A wrong write breaks |
|---|---|---|---|
| `Problem` (`luminus_terms/src/arithmetic.rs:195`) | A fact names one sort. `strict` has one entry for each fact, and strict only over the rational sort. `rational` is indexed by unknown. `products` is sorted, with no factor itself a product. | `luminus_rules_conversion/src/reading.rs:771-792` pushes to `facts` and `strict` apart, and `:372-378` truncates seven fields each by its own mark. `luminus_decision_procedures/src/products.rs:176` does `strict.resize(facts.len(), false)`. | `is_strict` falls back to `false` past the end. A fact marked strict that is not makes a refutation of the hole read a fact stronger than the hole states. |
| `Head` (`luminus_checker_unification/src/heads.rs:122`) | Each change to a head pushes the record that undoes it (`Change`). | `luminus_checker/src/loop_heads.rs:112`: `check.change_head(head, \|at\| { at.paths.push(path); (…, Change::PathPushed) })`. The caller writes the field and names the undo itself. | An attempt given up leaves a path that was not taken back. |
| `Checker` (`luminus_checker_state/src/checker.rs:109`) | `state.errors_said` was lent by `rules`. | 57 lends in 22 files, and the literals in `luminus_checker/src/definition.rs:300,339,345` take it apart and put it back together. | A state paired with another check. `ErrorsSaid` holds the check's `Identity`, and `admit` refuses it, at run time. |
| `Form` (`arithmetic.rs:49`) | Terms sorted by unknown, no zero coefficient: one spelling for each form. | `luminus_decision_procedures/src/search.rs:307` builds `Form { constant: ZERO, terms: guard.terms.clone() }` by literal, not through `Form::of`. It holds by construction, since the terms are copied from a form. | Two spellings of one form compare unequal. |

### They hold an invariant, and only their crate writes them today (11)

`Telescope` (`given <= count`, a frame given each value once; the fix
`6759a5070`), `Count` (the parallel arrays above), `Reading` (its
`facts`, `differences`, `guarded` and `unknowns` parallel to its
`problem`'s), `Apart` (`sites` and `members` parallel to the builder's),
`Rule` of `rules_in_force` (`keys` and `terms` derived from `lhs`: a
cache of something derivable), `Node` and `Head` of `rules_in_force`
(the tree indexes the rules), `Read` and `Reach` of the certificate
(each read once, in order; parallel to the steps), `Holds` (the order of
the grammar against the cycles), and `KindQuestion` (a `pub unknown`
beside the method `unknown()`: two doors to one fact). Their public
fields let a crate above break them, and none does.

### Guarded at run time (2)

`Ended` (checker_state): its `admissions` and `errors_said` go to
`admit`, which checks the identity. The tokens' `Writing`: its
`sequence` is an `InAttempt`, refused where its attempt was given up.

### Plain data, right to be open (28)

- Records returned by a rule: `Part` (conversion), `Record`
  (telescope), `Constructed`, `Address`, `Copy`, `Asked`, `Path`,
  `Offer`. `Offer`'s `expected` is an `Expected`, which only a rule
  makes, so what matters in it is already closed.
- Term forms: `Binder`, `Rest`, `Stated`. `Stated` is taken apart whole
  by `renamed`.
- Proposals the rules check: `ProofCase`, `TakenOver`, `Certificate`.
- Facts of levels as data: `Edge`, `Atom`.
- What a block gives its file: `CheckedBlock`, `Named`, `Failure`,
  `Export`, `Source`, `Written`, `Postponed`, `EnvironmentInWork`,
  `Ahead`.
- `Limits` and `Shortcuts`: a budget only refuses, and a switch only
  saves work (`CLAUDE.md`, A limit only refuses).

## How other checkers confine who writes the state

Each line is marked READ (with the path under
`/Users/me/dev/luminus2/reference/`) or taken from
`scratchpad/structure/others.md` on `main`, where its author marked it
READ.

- **rustc** (READ, `repos/rustc-extracts/rustc_infer_src_infer_type_variable.rs:58-93,140-150`,
  `…snapshot_undo_log.rs:18-32`). The storage of type variables is
  `pub(crate)` to `rustc_infer`, and its fields are private. A write
  goes through `TypeVariableTable<'a>`, a view that is made only by
  `storage.with_log(&mut undo_log)` and holds both. So a write cannot
  happen without its undo record: the pairing is the view's type. One
  undo log covers every table (type, const, int, float and region
  variables, opaque types, the projection cache). Our checker gets the
  same effect a different way: each layer marks its own fields
  (`OwnFields`) and keeps a `Trail` per table. The askers' `Head` is the
  exception, since its caller names the undo record itself.
- **Idris 2** (READ, `repos/idris2/src/Core/UnifyState.idr:80-108,198-283`).
  `UState` is a `public export` record: its fields are open to every
  module. What confines writes is a capability: a function changes it
  only if its signature asks for `{auto u : Ref UST UState}`. Each
  write is a named function (`removeHole`, `setConstraint`,
  `addConstraint`) built on `update UST { … }`. Ours is closer to
  rustc's: privacy to a crate, then methods.
- **Lean 4** (from `others.md`). `MetavarContext` has open fields, and
  `MVarId.assign` checks neither a prior assignment nor the type. Its
  authors keep that right by convention.
- **Gundry, McBride and McKinna, "Type inference in context"** (MSFP
  2010; READ, `papers/pdf/type-inference-in-context.pdf`, §4.1 and
  Fig. 2). Two points apply here.
  - A statement is *stable* if every information increase preserves
    it, and conjunction preserves stability (Lemma 2). So "this answer
    can be kept" is a property that composes over the parts of the
    answer, and is naturally returned with it. Conversion's
    `leaned`, `unwhole` and `owed` say "not stable" through fields
    instead.
  - The one write to the context that the algorithm does locally is
    `onTop f`. The local operation `f` does not write the context: it
    *returns* `Restore` or `Replace Ξ`, and `onTop` applies it. The
    change is a value the owner applies, not a write by the caller.

## 3. What follows

These are options, ordered by the mistakes they would prevent. For each
I give what it touches (counted) and what in git supports its place in
the order.

1. **Make the three "rested on" flags of conversion part of the
   answer.** Have a walk return what its answer rested on (the
   outermost variable leaned on, whether it read a `type` that is not
   whole, whether it met a premise), or record those three in the
   reads the memo already takes. Then a reader cannot forget to say it.
   Touches 7 write sites in 5 files of `luminus_rules_conversion`, 3
   `field_setting!`s and 2 readers.
   *Git:* `07ee70362` and `3d83c708b` each added a write a reader had
   missed; the faults file had 8 rows of a memo that outlived what it
   read. This is the only option here with fixes behind it on the very
   field. *Literature:* Gundry, McBride and McKinna's stability composes
   by conjunction (Lemma 2), which is the shape of a value returned with
   the answer.
2. **Give `fault` its place as a parameter.** Drop the message
   `Count::place`, or keep it only as the walk's position behind
   `CountPlace`. Touches 30 calls of `fault` and 28 hand-written sets in
   7 files of `luminus_rules_use_count`.
   *Git:* no fix names the field. I put it second for its size: it is
   the largest hand-kept set-and-put-back in the compiler, and the
   inventory's rule 5 (8 rows of state that outlived what it rests on)
   is this kind.
3. **Split `Count` by owner** into the log (24 fields, `log.rs` alone,
   with the invariant of its parallel arrays behind `push_into`), the
   replay's results (7) and the walk's position (8), and drop the 33
   `pub` that reach only the crate. Touches 46 fields and 8 files of
   `luminus_rules_use_count`.
   *Git:* `46bacb6a4` and `a233c4c2d` fixed two protocols of this log
   (subjects, `Began`) by making what it hands out private or not
   `Copy`. Both mistakes sat inside this struct.
4. **Let a type carry the undo record of each change.** Each change to
   an askers' `Head` becomes a method of `Head` that pushes its own
   `Change`, in place of a closure that writes `pub` fields and names
   its undo itself. Touches `change_head` and its 2 callers in
   `luminus_checker/src/loop_heads.rs`, and the 7 `pub` fields of
   `Head`.
   *Git:* `579145a6e` ("an attempt given up takes back every table it
   changed") closed 8 rows of this class by a destructuring. This is
   the same rule at a finer grain. *Literature:* rustc writes only
   through a view that holds the storage and the undo log together
   (`with_log`); the paper's `onTop` takes a change returned as a value
   and applies it itself.
5. **Close `Problem` behind makers.** `Problem::fact(form, strict)`,
   `unknown(rational)`, `product(..)`, and a mark and back that truncate
   every field at once. Touches about 20 lines of
   `luminus_rules_conversion/src/reading.rs` and about 15 of
   `luminus_decision_procedures` (`products.rs`, `search.rs`), plus the tests of
   `luminus_decision_procedures` that build a `Problem` by literal.
   *Git:* no fix names it. I place it here for what it guards: the
   statement of a decided hole that the rules check a refutation
   against.

Further options, with less behind them:

- **Lower to `pub(crate)` the `pub` that reaches nothing**, and turn on
  rustc's `unreachable_pub` lint, which refuses a `pub` field or item
  that the crate's root does not reach. That makes the count of public
  fields an exact one from the compiler. It touches the 38 structs
  named nowhere, and the lint finds the rest; it is mechanical.
- **Make `Checker`'s fields private**, with one maker, `into_parts`
  and the existing `state_and_rules`. Touches 57 lends in 22 files and
  4 literals. It prevents little that `Identity` does not already
  refuse at run time.
- **Split `Region` by owner**: the node tables with collection,
  refinements and reading, levels, reads, and the memos of
  evaluation. Touches 42 fields in 5 files of `luminus_values`. No fix
  names it.
- **Key a statement's lazy caches by the statement.** Today
  `StatementWalk::uses` and `name_places` are dropped by hand at
  `measure.rs:1644`. Put them in a cache keyed by the statement, or on
  the statement itself. Touches 2 fields and 5 files.
- **Settings in place of the remaining hand-kept pairs** I met outside
  the inventory's list: `Converting::comparing` (`convert.rs:986/996`,
  `1101/1203`), `Typing::reading_back` (`entries.rs`, 2 pairs),
  `Walking::reading_role`, and `Count::events` taken and put back
  around the replay (`replay.rs:717`).
- **Drop `KindQuestion`'s public `unknown`**, keeping the method.
  Touches 1 field.

## What I did not get to

- The other 128 public structs named outside their crate I counted but
  did not read. Among the 100 written from outside, the scanned writes
  of those I did not read are mostly twins.
- Who reads each field is in the script's output (`table` mode), not in
  these tables, except where it decides the kind.
- `State` of `luminus_values`, `Entries`, `Recursion` and the three
  memos I classed from their docs and their write counts, without
  reading each write.
- The six answers through mutable fields that the 29 November measure
  named: I did not find its list, so I cannot say which of them stand.
- The two pairs in `reading.rs` that skip the put back on `?` were
  traced by another session, not by me. Its finding, which I did not
  reread: they are harmless today, since every error between the set
  and the put back is a `Wrong` and each holder drops the reader; and
  `read_held_goal` (near line 1530) sets `source` and puts nothing
  back, which is harmless only because every entry sets it before it
  reads.
