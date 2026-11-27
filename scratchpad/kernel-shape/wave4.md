# Wave 4: the count of uses over a finished statement

On `refactor/count-over-finished-statements`. The wave is not whole:
this file is what a next session needs, and goes when the wave closes.

## Where it stands

- The log is records (`count.rs`): the member's, and one for each part
  walked through `Check::walked` or walked later. A `Part` event places
  a record where its part stands, and the replay reads it there and
  nowhere else. `Splice`, `Spliced`, `Nowhere`, `walks_placed` and
  `Wrong::Unplaced` are gone.
- A part walked through `Check::walked` (once `walked_apart`) carries
  its record (`Made::logged`), and the rule that takes it places it,
  once, wherever it was walked (`Check::stands`). So a part may be held
  across any closure: `Walked`, `Typed::kept`, `Typed::walked`,
  `again_kept`, `KeptSubject`, `walked_value`, the markers that made
  `Typed`, `Subject` and `Reserved` not `Send`, the `Send` bounds of the
  brackets and the `.kept()` list of `structure.rs` are gone.
- A build with assertions stops the replay where a record that holds
  events was neither placed nor given up (`each_record_placed`). Taking
  `Unplaced` away rested on "a walk no rule placed has its term in no
  node", which is false: a rule can read a part's term or value and
  never take it (below).
- Nothing else of the state to reach is done. Each driver walks a part
  that is no `walked` one in place, in the record that is being written,
  and the positions, the brackets that set them (`in_front`, `resume`,
  `computed`, `definition_walked`, `found_at`, `as_at`), the engine run
  once per member, `Check::spent` and `given_last` are as they were.

## What the code showed of the idea

**The table cannot be keyed by the node.** Terms are interned
(`luminus_terms`, `Term(Id<Node>, u32)`): equal structure is one term.
In `f(x, x)` the node of `x` is one and stands twice, and the two
places can be held differently (one argument erased, one used once).
A de Bruijn variable is one node under every binder. So where a part
stands is a fact of an occurrence, and only the rule that takes the
part knows the occurrence. The table is then a tree of records: each
part's, linked by the rule that takes it, in the order the rule takes
its parts, which is the order of the term. That is what the records
are. The idea holds with this key; "by the node" does not.

**A part read and never taken.** For every part to carry its record,
each driver walks every part through `walked`. Both were tried:

- The kernel's driver (`infer` and `check` through `walked`): the
  oracle admits mutants that change the default of a binder
  (`Default`, `memory/cells.lus`, `memory/paths.lus`,
  `actions/definitions.lus`, `meetings/contradictions.lus`). The
  default is walked, its value read, and nothing takes it, so its
  record was read nowhere and what it owed was never judged.
- The elaborator's `infer` and `check_against` through `walked`: every
  program still says what it said once an erased take logs again what
  its record owes of a class (an erased position logs no event, so a
  record placed there would be counted where it is not). But the
  guard stops nearly every program: records that hold events are read
  nowhere. A count before the guard found 158 such replays on the
  programs of `tests/`, among them a field read taken as a subject and
  then dropped (`EnterSubject, Part, Leave`) and what a declared type
  owes (`Oblige`).

So "a rule says where a part stands when it takes the part" needs
first that every part read is taken or given up, which the types do
not hold: a `Typed` can be dropped, and a reader of its term or value
takes it by reference. The inline log hid this, since a part's events
stood where it was walked whether or not anything took it. The next
step is that audit, made a rule of the types: a reader that does not
take a part gives it up by value, so that dropping one does not
compile, or at least is stopped by the guard in every program.

**Positions are typing's, not the count's.** Rules read where a part
stands while they type it: `standing` (some twenty places of the
elaborator choose what to write by it), `computed_here`,
`compiled_here` (the verdict of a call), `held_here`, the erased count
(a local in an erased position is its value, rule 1), `tracked` and
`checked` counts. So a rule still enters a position before it asks a
part: it is the modality of the judgement, as Agda keeps a quantity
(note 04, section 5.1). What can go is the event logged there: the
take can write where the part stands, once every part carries its
record. The brackets `in_front` and `resume` set that modality for a
part written where its statement began or where a part that waited
stood, and stay for it.

## What is settled, and what is not

**A statement not finished at its end.** Settled on paper, not built:
the engine runs over the statements of a sequence in their order, and
stops at the first one not finished; the ones after it are counted
when it is finished, and the end of the definition is one more point
where that happens. Every criterion holds: the count goes in the order
of the source whatever order unknowns were solved in, so a use that
arrives late is judged as one in order, nothing is assumed, and the
verdict is the kernel's, which runs the same engine in the same order.
What it costs is the search: one in a statement after the one that
waits reads the state where the engine stopped, and the uses of the
finished statements after it read and not applied, and it waits on
the open unknown where its answer depends on what that unknown may
spend. On the base no counted unknown is open at a statement's end
(`09-counts.md`, section 3), so the engine never stops there; in
`tests/memory` the loops are 23, none with a search after them.

**The engine per finished statement.** Not built. What stands in the
way, beyond the audit above:

- The replay writes the refinements of the region: `Event::Refine`
  defines a variable again, and the end of a branch restores what was
  in force (`replay.rs`). Run between two statements of a walk that is
  typing under refinements of its own, it would undo them. The
  analyses need refinements of their own, read by the class questions
  they ask (`held`, `built`, `through_refined`).
- An attempt given up rolls the log back (`Count::back`). The state of
  the analyses after the last finished statement would need the same,
  or the engine must run only at points no attempt spans.
- A record placed at a `later` is empty until its walk is taken up, so
  the statement that holds it is not finished until then.

**What the search reads.** Not built; `Check::spent` reads the index of
uses by local as before. Once the engine runs per statement, `spent`
is the state of the uses analysis at the last finished statement, and
the uses the same transfer finds in the records of the finished
arguments of the call in work, read and not applied. Every argument
then carries its record, which needs the audit.

**A token given last.** Left as it is. Making it an unknown solved by
the search at the end of its call needs the search to read the uses of
the call's other arguments from their records (the audit), and the
engine per statement for what came before the call. Nothing else was
found in the way: its moves are statements bound in front, written
after what the later arguments bound, as now.

**Programs.** None was written: no new way to be wrong exists yet, since
the order of the count is what it was. When the engine runs per
statement: a use that arrives late, a statement finished at the end of
its definition, and a token searched while an argument of its call
waits.

## Counts

One check of the base, `luminus check --root std=library
library/prelude.lus`, in the profile `cargo test` builds:

| | `refactor/kernel-shape` | this branch |
|---|---:|---:|
| Instructions | 22.74 G | 22.68 G |
| Most memory held | 60 MB | 59 MB |

The records cost one `Part` event for each part placed and twelve
bytes for each event; nothing grows with the scope. The counts the
brief asks of the engine (nodes read for each statement, statements
counted when they end and later, paths made) wait for the engine per
statement: it still replays a member once.

## The brackets left

`in_front`, `resume`, `computed`, `definition_walked`, `found_at` and
`as_at` still take a closure. None needs to be `Send` now, and each sets
a modality of typing or reads the path at a `later`; `computed` is the
rule of `constant e` whose type is found from it. `aside` walks a part
whose record is placed nowhere. Each goes, or becomes a step, with the
engine per statement and the position written at the take.
