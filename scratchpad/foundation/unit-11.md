# Unit 11: elaboration by lifetime

`s2 f4` with `s2 f7`. The 90 fields of `Elaboration` split by how long
they live, so that an attempt given up drops all it appended, and a
stack of the context cannot fall out of step with another.

## What an attempt leaves today

A probe counted, at each `give_up`, the fields an attempt had grown,
over every program of the suite. Five fields grow in eight kinds of
attempt; nothing grows in the kernel's own trials, the requests of
`meetings.rs` or `ask_at_last`.

| Kind of attempt | Site | A program of the suite |
|---|---|---|
| a candidate measure | `measure.rs`, `ends` | `loops/measure.lus` |
| the table of the candidates | `measure.rs`, `order` | `termination/order.lus` |
| the quiet decision of a cast | `expression.rs`, `decided_equation` | `elaboration/eta.lus` |
| a quiet decision of a content | `contents.rs`, `proved` | `memory/valid.lus` |
| the fields of a `Lexicographic` | `decided.rs`, `lexicographic` | `arithmetic/lexicographic.lus` |
| the arithmetic of the closure | `equality.rs`, `numbers_equal` | `arithmetic/hypotheses.lus` |
| a fact of a judgment | `judgment.rs`, `instance`, `bound_at` | a test of several files, named in the report |
| a goal the search proves | `tokens.rs`, `prove` | a test of several files, named in the report |

What grows, and what it means:

- `unsettled`: unknowns the attempt made, which the trail marks dead;
  each end of a statement skips them.
- `hypotheses`: the index of the scope, entered by the first question.
  Entered inside an attempt, it holds the types of fields that the
  kernel's rollback releases. A later question reads a value that no
  longer exists, or another value made at its index since. This is a
  defect nothing rules out.
- `waiting`: not seen to grow, but `Elaboration::wait` links a step to
  an unknown with no entry on the trail. A step that waits inside an
  attempt on an unknown made before it stays linked after the attempt
  is given up, holding released values.
- `imported`, `site_places`, `rule_mentions`: aligned with the builder,
  which no rollback shrinks. They are right as they are.
- `names_read`, `reads`: what the block depended on. An attempt given
  up still read them to give up, so they are kept on purpose.

## The structure

`Elaboration` keeps `names` and `program` (the run). Every other field
moves into one of these:

- **`Unknowns`** (`unknowns.rs`, new): the entries, the steps that wait,
  `ready`, the trail and its depth, `solved`, `unsettled` and
  `unsettled_walks`. `wait` puts its link on the trail. Giving up
  truncates the entries the attempt made, along with what they link.
- **`Logs`** (`logs.rs`, new): each thing an elaboration appends and an
  attempt must drop. That is the diagnostics, `not_checked`, the
  reasons, the leans, the late values and comparisons, `lifted`,
  `known_owed`, `formers_owed`, `thawed`, the written fields,
  `held_late`, the signature holes, `fuel_makers`, `fueled`,
  `as_written`, the decisions kept, the reservations decided and the
  index of the hypotheses. A map becomes a log of its inserts, so it can
  be truncated. `Logs::mark`, `truncate(mark)` and `absorb(other)`
  each name every field by destructuring. A field added later does not
  compile until it says how it is dropped and kept. The cost follows what
  was appended since the mark.
- **`Context`** (`context.rs`, new): one stack of `Frame`s in place of
  the parallel stacks. The kinds are a front (`Writing`, `Body`,
  `Closed`), an open statement of a block, a part with ends, a loop with
  its fuel, a function written in a body with its fuel, a call in work,
  and the function of a definition. The function frame holds `self` and
  `Self`, `self_function`, `self_label`, `self_closed`, its body and its
  result parameters. Each frame keeps the index of the frame of its kind
  that it hides, so the innermost of a kind is O(1), as a name in scope
  is. `elsewhere` sets aside the frames of the kinds it sets aside
  today, and keeps the rest. The 14 hand saves of the `self_*` fields
  become pushing a function frame.
- **The block** (`Block` in `elaboration.rs`): the writer and what is
  aligned with it, the scope tree and the alias versions. It also holds
  `own`, `own_types`, `fields`, the cycles, `decided`, `kinds_least`,
  the places and the reads.
- **The statement**: the statement and its index, `standing_at`,
  `writes`, `name_places`, `sequences_ended`, `reservations_open`,
  `statements_made`, `defining`, `forming`, `mentions_untyped`,
  `closing` and `refined`. `start` builds a new one, so a field added to
  it cannot be left out of `start`.

An `Attempt` holds the kernel's checkpoint, the mark of the unknowns and
the mark of the logs. `give_up` truncates both, and `keep` keeps both.
`block_types` is written nowhere, and goes.

## Proof

The suite, unchanged. The table above names a program of the suite for
each kind of attempt that was given up after it appended. Each of those
attempts now runs over the new structure, so I add no program for a
kind that already has one (`tests/CLAUDE.md`). The hypotheses defect
has a program only if one shows it, and a second wrong value is a
coincidence of indices, so I don't expect one.

## Documents

`luminus_elaborator/CLAUDE.md` says what the crate is for, then gives
one line per module. Its prose moves into the header of the module it
is about, where the header does not already say it. What spans modules
stays in the crate document. Stale headers are corrected on the way
(`literals.rs`, `names.rs:184`).

## Steps

Each step passes `check.sh`, then is pushed and rebased on
`origin/main`:

1. `Unknowns`, with the trailed `wait`.
2. `Logs` and the attempt over both. The hypotheses index becomes a log.
3. `Context`.
4. The block and the statement.
5. The crate document.

The branch is `unit/11-0gwvzp`.
