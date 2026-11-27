# The record of a block: what is open

Stage 2. What a record is, its key, its reads and how a run takes one
are in the code and its documents: `luminus_records` (its `CLAUDE.md`
and the top of each module), `luminus_cli`, `records.rs`, and
`compiler/architecture.md`, What a run keeps. Delete this file when
stage 2 closes.

## Open

- **An `Elaborated` is admitted by who makes it, not by its type.** Its
  fields are public, so a block reaches the names of a file through
  `Names::add` whether or not the kernel admitted it. `elaborate`
  admits before it gives a block that stands, and `take` admits before
  it gives anything, but a hand-built `Elaborated` would pass. The type
  would carry it if an `Elaborated` that stands held the kernel's
  `Admitted` and took its block from it (a block that does not stand,
  or a statement with no member, holds none). That is a change of the
  elaborator's type, for after wave 5.
- **A block that did not stand, or said anything, has no record**, so
  every check that has it elaborates it again: its messages name what
  the source names where they stand. It is most of what records leave
  to elaborate: on a warm check of the base, 40 blocks of 67 and 874,895
  of 977,292 steps; on the run of the tests before a commit, 8,259
  blocks and 96.5 M of 229 M steps, since most programs of `tests/` are
  about an error. A record of a failed block would keep its diagnostics
  with their places, and the terms they print as the elaborator wrote
  them.
- **A lemma that states a rule of computation has no record**: its rule
  is derived when its block is elaborated (`rule_stands`), with the
  rules in scope; a record of it would keep the order it found, or ask
  it again on a hit. On a warm check of the base, 26 blocks and 92,700
  steps.
- **A hit after a rename**: the names of members are paths of names, so
  a rename drops every record that read the member, and the interface
  in a user's key names the members its type mentions by name too.
- **The bytes**: the names of blocks are written in full in each
  record; a table of names, or a record of a module, would hold them
  once.
- **A record of a module** (`Below`, the text of the file) above the
  records of its blocks, as note 08 proposes, so a file that changed
  nothing below verifies once.
- **What noting the reads costs a run with records.** A run that keeps
  none notes no read (`Reads`); one that keeps them notes each part
  once a source, a bit for a repeat. One check of the base noted 8.31 M
  reads of 66,034 distinct parts, 80% the kind of a member through
  `gives_proof`, `only_when_closed`, `height` and `known`. Not measured
  since.
- **The hashes of the base are made again in every run.** `Naming` and
  `Hashes` are memos of a run, one for each thread at work. A test
  process makes thousands of runs over one base, and each hashes again
  the parts of the base's blocks its records read. Frozen with the base,
  they would be made once a process.
- **A parting that comes and goes.** Twice in seven runs of the tests a
  record held and parted from its elaboration with records off: once
  in a run before a commit, which no test then failed on (a base's
  report is dropped and a file only reached says no fault), and once in
  a closing run, `tests/levels/variance.lus`, the block of
  `one_type_of_kinds = same(List(Type), kinds, more_kinds);`, its reads
  agreeing and what it gives differing. The statement is in no other
  program, so the other record came from a check of the same text: a
  rewrite of the program, or the program under the other check. It did
  not come again alone, nor over the store of its meetings, nor in a
  closing run since. Two records of one key that both hold in one
  scope and differ say the elaboration read something no read asks, or
  that it depends on the order of the threads, as a shape admitted
  first by another may. The run of the tests now fails on any parting,
  holds every value of a key that holds, and names the part of what the
  block gives that differs, so the next one says where.
- **Before a commit, records save little.** The run before a commit
  took 4,876 blocks and elaborated 45,663: 1.8 M steps saved of 230.9 M.
  Each tuning has its own key, so its checks take nothing, and most
  programs are about an error, so their failed blocks have no record.
  It wrote 31,600 records, 123 MB. The closing run, where meetings check
  every rewrite and pair, is where they save: 904 M steps of 3,437 M.
- **Eight values a key, and the meetings.** In a closing run 33,716 of
  249,373 writes were let go as the ninth value of a key: a statement
  every rewrite of a program leaves as it was, with reads that differ
  between rewrites, as a name of the file before it.
- **The records-off tuning checks the programs as written, not their
  rewrites.** A record that holds where it should not shows only where a
  check holds it against an elaboration. The defect this piece found (a
  record kept statement numbers of its file) showed in the meetings,
  where a rewrite moves a block, and in no program as written. The
  closing run could check the meetings with records off too, at the
  cost of the meetings without records.
