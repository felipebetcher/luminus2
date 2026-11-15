# Unit 11b: the oracle checks a mutant from where it changes

## What was measured

On this machine (4 cores), `main` at `2c3b7c8`:

- a landing: `check.sh` 183 s, the closing run 740 s. The closing run
  shows 165,707 of 408,083 mutants: unit 51a's selection keeps one
  mutant of each kind of the base, which holds 245,532 of them.
- every mutant of the base, one kernel each (default limits), traced:
  copy and freeze 131 s, the kernel 834 s of CPU. With the kernel with
  no shortcut beside it, as the closing run does, that is about 900 s
  more of the four cores: the 15 minutes 51a cut.
- where it goes: blocks of one member hold 835.9 of the 837 s. Five
  members hold 680 s, one alone 360 s (25,007 mutants, a walk of 97,145
  steps each). Checking from the start of the changed member would save
  3%: the square is inside one member.
- how far a mutant is refused from its change: a trace of the forms the
  walk visits, against the walk of the block unchanged, finds where it
  first differs. 99.6% of each mutant's walk is before its change. The
  median refusal is 7 steps after it, 90% within 56, 99% within 594.
- 35% of the base's mutants stand in a sequence, and every one of them
  is refused while that sequence is walked. The other 65%, and most of
  the cost, stand in large terms with no sequence around the change:
  proofs written as calls. So a statement is too coarse a place to
  resume at; the sequence loop is not where the walk must be taken up.
- where the trace sees the change, the refusal comes inside the walk of
  the term that holds the change (its parent) for all of them (58% of
  the mutants). Walking that term again from its start, until the
  refusal, is 1% of the work of today. For the rest the trace sees no
  difference before the refusal (a mention changed for a mention, a call
  with one argument fewer): those too are refused right at their change.

So the kernel's walk need not become a machine whose state is in the
heap. The thread's frames above the place of a change are never needed
to refuse it: the refusal comes inside the walk of the term around the
change. The prefix is what is to be shared.

## The design

**One walk, and alternatives tried in place.** The kernel admits a
block with *tries*: pairs of a term of the block and another term of the
same block. Where the kernel's driver first walks a term that has tries
(`infer` or `check`, typing.rs), it walks each alternative instead, at
the same place, against the same expected type, from the state the walk
has there, and rolls the whole state back; then it walks the term
itself and goes on. A try answers `Refused(reason)`, `Walked` (the
alternative stands where it was tried), or `Read` (it was not tried,
below). This is the mutant schemata of Untch, Offutt and Harrold (1993)
and Major's conditional mutation (Just et al., 2011): every mutant in
one program, chosen at the place it changes. It is AccMut's fork at the
mutation point (Wang et al., ISSTA 2017) and split-stream execution
(King and Offutt 1991; Tokumoto et al., MuVM, 2016), with the region's
trail in place of `fork()`: the elaborator already rolls back an attempt
that way (`Check::checkpoint`, `rollback`).

**Why a try answers what a check of the whole mutant answers.** The
mutant is the block with the term T replaced, T a term that stands at
one place of the block. Until the walk of the block reads T, the walk
of the block and the walk of the mutant are the same walk: the terms
above T differ only by which term their slot names. So at the first
read of T, the state is the mutant's state. Where that first read is
the driver's walk of T, the walk of T' there is the mutant's next step,
and a refusal of it is the mutant's refusal: no rule catches a refusal
of the driver's walk of a term (those that catch are class questions
and walks of a type, which call no driver). So three things are watched,
and each makes the try `Read` and leaves the mutant to a check of its
own, as today:

- T is read before the driver walks it (a rule looks at its form
  first);
- T itself is read while T' is tried (a label's rest, a body unfolded,
  that reaches T, where the mutant would reach T');
- a try that stands where it was tried (`Walked`): its refusal, if any,
  is above T.

Reads are watched by the reader of the block's terms: the kernel's run
over a block with tries reads through a reader that notes a read of a
term that has tries. The run of every other admission reads the block
itself, so the ordinary check is not slower: the tries are a type
parameter of the run, `Admission<'s, T: Tries>`, and `()` has none; the
hook is a method of `Run` whose default does nothing.

**The state of a try.** `Check::checkpoint` and `rollback` cover the
region, the log of the count and the mentions. A try needs every field
of `Check`, `State` and the run: the steps left, the facts about levels
and the ranks (they have their mark and undo), and the small fields of
the rules. One method saves and restores them, and destructures each
struct with no rest, so a field added to the check does not compile
until it says how it is restored.

**The terms of the tries.** The oracle writes one block per piece of
its work: the block copied unchanged, and for each mutant the term
around its change written again with the change (`copy.rs`), kept
beside the members. Freezing keeps them (`TermBuilder::freeze_keeping`,
which gives the frozen term of each term it is asked to keep), and the
block's members never reach them, so the block is admitted as its copy
is. A try is at the nearest term above the change that stands at one
place of the block (a term with a site below it is written once for
each place; one with none is one value wherever it stands, and its
parent is taken). Changes that are not of a term (what a definition is
stated to do, how it ends, a rule it reads) and changes at a member's
root are checked whole, as today.

**Cost.** For each piece: a copy of its block with the terms of its
mutants (O(the block) and O(each changed term)), one walk of the block,
and for each try the walk of its term to the refusal, with a rollback
of what it made. A mutant left to a check of its own costs what it
costs today.

## What changes, and for whom

- `luminus_kernel`: `Run::tried` (a hook at the start of the driver's
  `infer` and `check`, default nothing); `Check::trial`, the state of a
  check saved and restored whole; `Admission` generic over its tries;
  `Kernel::admit_trying`. Rules are not touched. A field added to
  `Check`, `State` or `Admission` must say how a try restores it: units
  25, 16b (`given_last`, `fill`), 28, 39 and 27 meet this where they add
  one.
- `luminus_terms`: `TermBuilder::freeze_keeping`.
- `luminus_cli/tests/oracle/`: a piece is a block and its tries; the
  mutants not refused by a try are checked whole. 51a's selection of
  the base goes: the closing run shows every mutant of every block.
  The run before a commit keeps one mutant of each kind, and checks
  each of those both ways, by its try and whole, which must give the
  same answer: the evidence that a try is the check of its mutant.
- `tests/CLAUDE.md` (The oracle, The run that closes a phase) says what
  is true after.

## Steps

1. The trial of a check's state, the hook, and `admit_trying`, with
   tries given as terms of the block. Measured on the base: how many
   tries answer, the time.
2. The oracle on tries; 51a's selection removed; both ways in the run
   before a commit. Landed with the closing run timed against 740 s.
