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
std=library library/prelude.lus`), dev profile, before and after:

- 96 to 98% of the answers of each memo read nothing that may change and
  last the check. The pairs: 184,874 of 193,488 kept (the count of kept
  doubled, since a fit is kept now, under its own key).
- Answers that hang on an unknown: 47 of the waiting ones on the base
  (stuck), 301 of the walks. Two of each were dropped by a solution.
- The class memo answers 43% of its questions (314,126 of 726,020), was
  42.6%. Of the 412k misses, only 255 are of a key kept before and
  dropped; 20,712 are hidden by the floor (a refinement came in after
  the answer). The rest are new keys: a type is evaluated again to
  another value, which no memo by value can answer.
- `stuck` answers 47% (451,680 of 955,819), was 42%.
- Steps of evaluation 8,697,067 before, 8,760,416 after (+0.7%); turns of
  conversion 662,044 to 660,130; the nodes of spines walked by the
  steps that compare 421,626 to 358,199. Instructions +1.2%.

The steps rose, and the cause is not found. Ruled out: the directed key
(an undirected one gives the same steps), the order of answers kept
over one another, the position (forgetting all at a move gives the
same). With every answer living in the refinement in force, as before,
the new code takes 9.16M steps, so what answers outlive pays for most of
the cost; the rest seems to be the reads an answer read again now tells
the reading in work.

## Depth of a spine that waits

The program: `Stream = type { Make(head: Natural, tail: function (n:
Natural) -> Self) }`, and `Equal(s.tail(one()).tail(1)....head,
s.tail(1).tail(1)....head)` at depth d. Levels walked to the head to
tell a neutral waits (`towards_weak_head`), over the base: d = 50: 4,900
before, 98 after; d = 100: 19,800 before, 198 after. Nodes of spines the
steps that compare walk: 5,605 and 21,205 before, none after.

The steps stay the square of d (+44k at 50, +162k at 100): the rule of a
projection evaluates its subject's term again at each level to give the
earlier fields to the telescope (`typing.rs`, `field_type`, `project`),
and the elaborator does the same where it asks whether a dot names a
constructor (`expression.rs`, `stands_for_a_type`, `check.value`). A
term evaluated again is new nodes, which no memo by value can answer.
The fix is a question of its own: share the value of a term in an
environment, as `suspended` does for an argument, or give the earlier
fields to the telescope without forcing the subject.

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
- A cell outlives a move of the position: a definition of the block
  opened where its cycle was whole keeps its body in the cell of its
  mention, and a position where the cycle is not whole reads it there
  (`State::unfold` reads the cell before it asks `Run::whole`). Not
  shown by a program; to be checked.
