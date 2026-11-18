# What the design costs

Each operation of `../Design.v` counted in primitives, and each count set
against the least any design can do. `./check.sh` builds this directory
against the design at `16320a3f`, in a few seconds, with Rocq 9.2 in the
opam switch `luminus-model`. It reads `Design.v`, `DCore.v`, `Lower.v` and
`DCost.v` from that commit. `Axioms.v` prints what each theorem rests on: every one
is closed under the global context, with no axiom and nothing admitted.

## The primitives

An implementation cannot do without these four:
- **look**: one access to a table by a key of bounded size. Whatever
  answers "what holds for k" accesses the store at least once.
- **write**: one entry written or removed. A fact, a log entry, a check
  kept or taken off, a binding, an item of a record, and a pointer to a
  scope given back are each one write.
- **compare**: one item of a record against the state, or one answer
  against another. It is the unit of `check_reads_every_item` (Lower.v).
- **order**: two ready items compared by stage, then by place in the
  text. Taking the least of several cannot avoid it.

The time of a primitive is not proved. A look's O(1) is the expected time
of a hash table, assumed. That is the one thing about cost left unproved.

## What is proved

A count is "a function of what the operation reads or writes" in two
senses. The count is a formula in the operation's own arguments. The
operation gives the same result on any two states that agree on what the
count reads (`*_reads_only`), so neither depends on the size of the
scope, the block or the program.

| Operation | Count | Theorem | Lower bound | Meets? |
|---|---|---|---|---|
| a reading (`Depth`, `TypeAt`, `ValueAt`, `KnownAt`, `InForce`) | 1 look | `reading_reads_only` | 1 | yes |
| `AtLeast`, `Final` | 1 look + 1 compare | `reading_reads_only` | 1 | yes |
| `NewCell` | 1 write | `reading_reads_only` | 1 | yes |
| tell | 1 look (C1) + 1 order (C1) + the cells of an owned fact's value + 1 look (the entry) + 1 compare (the join) + 0 or 1 write + 1 look (the index) + 1 write per check woken | `tell_cost`, `told_is_its_effect`, `tell_reads_only`, `tell_writes`, `woken_is_the_index` | each woken check runs again | yes |
| a check taken off the list, or asked whether it is still kept | 1 look by its place (`same_check`) | — | 1 | yes |
| put / leaving its extent | 1 write (and 1 look for a refinement) / 1 write | `put_cost`, `put_reads_only` | 1 | yes |
| the key of a question | \|uses\| looks (the view) + \|uses\| reads (the key) | `view_reads_only`, `view_length`, `key_cost` | \|uses\| (`key_cost_is_least`, on `key_reads_every_used_variable`) | yes |
| answering again from a record | 1 compare per item, stopping at the first that differs; all of them where it answers again | `judge_is_agreement`, `judge_count` | \|record\| (`judging_cost_is_least`, on `check_reads_every_item`) | yes |
| an attempt | inside work of a later stage, a trial: nothing. Otherwise it opens a frame, which is a step: 2 writes (the place advanced with the mark put there; the checks around set aside) | `attempt_cost`, `attempt_opens_a_step` | 1 | yes |
| settling a body taken back (`settled`) | 1 look: the first check it kept that waits on a fact made outside, held in the order kept | `settles_reads_only`, `settle_cost` | 1 | yes |
| taking a failed body back | 1 write per entry it wrote | `undo_cost` | 1 write per place that changed (`restoring_writes_every_change`) | yes |
| a frame kept | inside a block: 1 look. A block's try: per fact it told, 1 look and 1 compare of old and new answer, then 1 write per check woken | `committed_reads_answers`, `committed_is_by_told`, `committed_is_what_was_told`, `commit_cost` | each woken check runs again | yes |
| the fixpoint before a choice | 2 looks: the count of checks waiting outside, and whether anything is ready | `waits_outside_reads_only`, `next_item_reads_only`, `fixpoint_cost` | 1 | yes |
| taking the least ready item | O(log r) orders with a heap, r the items ready in the frame | `next_item_reads_only` (it reads only the ready items) | log₂ r! orders to take all r (`sorting_needs_height`) | yes, up to a constant |

### The frame kept

The design states what a kept frame wakes by answers: the checks set
aside whose fact's answer the frame changed. `committed_is_by_told` shows
these are found from what the frame told. Its log is what it added in
front of what it found, and a fact's answer changes only where an entry
was added, so one look at each told fact's old and new answer finds them.
`committed_is_what_was_told` drops even that compare where each fact told
holds an answer other than before, which the join's laws give.

### Taking a ready item

This is the one count that follows what surrounds the operation, the
number ready, and it is forced. Items are kept in the order work runs,
which follows the order of waking. A frame takes them in place order,
because its verdict must not follow the order of waking. So taking all of
them sorts them. No procedure that compares places and puts n items in
order has a path shorter than log₂ n! comparisons (`sorting_needs_height`).
That is about log₂ r per item, which a heap meets.

## How far it holds

- The counts are those of an implementation that holds each table the
  design writes as a list (facts, forces, checks kept, open questions) as
  an index by key. Each `*_reads_only` theorem shows the list's walk
  depends only on the entries the index gives.
- The orders of places assume places held as labels in an
  order-maintenance structure, so comparing two places is one primitive.
  As the design writes them, as paths (`earlier`, `at_or_after`), a
  comparison costs the length of the paths.
- C1's check is one look and one compare where a frame's start is a
  counter taken at its entry, and each hole keeps the counter of its
  **latest** making (`Frame.v`).
  - One half is proved over the design, by induction over the seven
    relations (`frame_stays_after_its_mark`). From a state where work and
    every kept check are at or after the mark, every state a run reaches
    is so too, and the mark is given back. That includes a woken check,
    which runs at the place it was kept. So a hole made in a frame's run,
    nested frames included, passes C1's comparison of places
    (`hole_made_after_mark`). A frame opened inside starts strictly after
    the mark around it, so no two frames share a mark
    (`inner_mark_after`). The counter never accepts what the places
    refuse.
  - The other half is argued: a hole whose place is at or after the mark
    was made since the frame's entry. It rests on names being opaque: a
    rule holds a hole only by making it or reading it from what lives on.
  - It fails if a hole keeps the counter of its first making. A question
    whose round runs again (`rounds_again`) runs its rule again from the
    same state. It enters a frame again at the same place and makes its
    holes again at the same places. At the second entry, a hole of the
    first round has a first counter below the frame's new one. So the
    counter refuses a tell that the places admit.
- The lower bounds are in the comparison model, which is what the design
  gives a rule: places are compared, not computed with.

## Not proved

- The time of a primitive, and that a look is O(1).
- That a hole whose place is at or after a frame's mark was made since
  its entry (the half of the counter's agreement argued above).
- The cost of a rule's own steps. They are the rule's, counted by the
  readings, tells and asks it makes.
