# Answers that keep what they read: what is left

The answers of the region are `Answers` (`luminus_kernel`,
`answers.rs`), each kept with what its reading read. What follows is
what this piece learned and left.

## Conversion as a loop over pairs

Not needed for the answers. A reading is a place in what the region
notes (`ReadingStart`), and what a pair read is what was noted between
the start of its first turn and its answer: nested comparisons are
inside that span, and no frame has to bound it. So conversion still
nests a level for each level of the values it compares, on the stack
that grows, and the loop of note 02 (item 3) is its own piece: a sequence
as a loop, with the frame "the answer of this pair goes to key k" in
place of the variable `first` of `compare_pairs`.

What the span costs: a pair whose comparison tried something first and
passed over it still counts what the trial read of refinements and of
the position (`passed_over` takes back only the unknowns it met). That
shortens a life and never lengthens one.

## What the counts showed

On one check of the base of the library (`luminus check --root
std=library library/prelude.lus`), dev profile:

- 96 to 98% of the answers of each memo read nothing that may change and
  last the check.
- Steps of evaluation: 8,696,561 before answers kept their reads,
  8,069,339 now (-7.2%); instructions 22.73G to 21.88G; peak memory
  54 MB to 45 MB. What is left above the old count, in 18 blocks of
  1,150, is the directed key of a pair: 823 pairs asked are kept the
  other way round.
- Kept and read again, by memo: pairs 96,700 kept, 4.6% read again (a
  pair decided in its own turn is not kept); types 99,916, 22.6%;
  neutral types 36,626, 23.9%; through 32,903, 66.7%; stuck 70,708,
  60.8%; walks 239,922, 16.0%. A walk answered at its leaf is kept: not
  keeping the 45,573 of them takes 0.45% more instructions. At their
  most in one check the memos hold about 1.5 MB together.
- Of the class memo's misses, 20,712 are hidden by the floor (a
  refinement came in after the answer). Of what was left, `values.md`
  says what a term with one value closed.

## Open

- A read of a variable with no value is noted nowhere, so a waiting
  answer is hidden under every refinement that came in after it (the
  floor), not only under one that defines what it read: 20,712 class
  questions and 6,066 stuck ones. Noting those reads as `met` notes
  unknowns would make it exact, at a note for each such read.
- No program shows an answer that outlived an unknown it read, nor the
  position: with either drop taken out, the programs of `tests/` say the
  same. A stale "waits" is followed by a path that opens again by itself
  (`held_step` against a number; conversion blocks on a head that is an
  unknown before it asks), and a value of the block in work is evaluated
  again after a move. The drop stays for the principle; a program that
  shows it is owed.
