# The catalogue on the machine

Every run the catalogue's theorems state (`../catalogue/`) is run on
`../Machine.v`'s evaluator beside Design.v's, and the two ends are
compared. `./check.sh` does it in about twenty seconds. It builds:
- the design's files as of the commit the catalogue names (71d2a69d);
- Machine.v and the catalogue as they are;
- `Cases.v`, written by `generate.py` from the theorems' statements.

It then prints, for each run, how the two end.

`check.sh` builds the design's files and the catalogue once, and again
only where the pin or the catalogue changes; a later run builds Machine.v
and the cases, in about ten seconds. `quick.sh` runs it with the search's
quick check (`../search/README.md`). `dump.sh` writes the quick check's
systems whose every order ends alike, with how they end, to
`compiler/crates/luminus_machine/tests/corpus/quick.txt`: what the
machine in Rust is compared against.

`Library.v` holds the harness:
- `on_design` runs a case as the catalogue does.
- `on_machine_by` runs it on the machine, with the same block and the
  same facts in Root. It runs in two orders: the first step enabled each
  time, and the last.
- `compared` names how they end. It compares the answer, or the refusal
  with its data, and each fact's latest value.

## What was found

Machine.v as of the commit of this text, against the catalogue at 65a92c63.

| How the two end | Runs |
|---|---|
| the same answer or refusal, data and facts | 143 |
| the design waits on a fact; the machine refuses the block, and its log names that fact | 17 |
| the design waits; the machine refuses the inner attempt as stuck, and the block answers (`what_a_failure_leaves 1`) | 1 |
| not comparable: the run starts inside an open question, which no conductor reaches (`cycles 4`) | 1 |
| the machine's two orders end apart | 0 |

In each of the 18 refusals as stuck, the fact waited on is made inside
the group that went quiet: the block's own facts and holes. Nothing can
tell it any more, so the refusal reads nothing that could still change.
This is the condition #1038 asks of a refusal as stuck. A wait on a fact
another block may still tell is not refused: `wide.ml`'s program "a
block reads another's fact through an attempt" waits in every order.

The machine runs two cases by hand, since their conductor asks two
blocks. Each runs in both block orders and both step orders, and all
four runs end alike:
- `attempt_settles_its_own`: the reader refuses with its own data (41),
  and the log says so.
- `one_teller`: the second teller's tell of the first block's fact
  fails; the log names the fact.

These are not run, because no block run states them:
- the lemmas for every value: `tail_puts_are_one_extent`,
  `shortcut_changes_nothing`, `a_hole_is_its_blocks`, `joins`, the
  last two conjuncts of `order_of_waking`, `c1 <> c0`;
- the budget cases: `stopped_not_answered`, `loop_stops`.

Cells are named alike on both: the machine's places are Design.v's for a
program that runs in sequence. The searches route by arithmetic on a
hole's name (4.1, 4.3, 4.5, `hole_tried_in_either_order`), and they end
the same.
