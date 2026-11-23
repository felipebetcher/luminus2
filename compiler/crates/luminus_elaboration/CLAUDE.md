# The elaboration

The elaborator's core on the checker (`scratchpad/kernel-on-machine/design.md`,
The elaborator's core). It runs beside the elaborator of today
(`luminus_elaborator`), which is read for what it found and copied in
nothing.

- **The language** is the checker's (`luminus_checker::language`), listed
  lifted over `Elaborating`, then the rules of this crate: the questions
  the checker asks of a term that is a hole (`holes.rs`), `Unify` and
  `Prune` (`unify.rs`), the block (`block.rs`), and `Equate`, the
  language's equation. No rule of typing is written here: what the
  elaborator adds is the reading of the source, the holes it opens and
  its searches.
- **The names** are those of today's elaborator (`luminus_elaborator`,
  `names.rs`): the names of the file the blocks before give, and the
  modules of the run, each complete before the run and read by
  lookups, which the world holds (`Syntax`).
- **What a value is** is the checker's: the walks over values
  (`luminus_checker::unification`, `pruned_scope`, `rename`) are its, and
  this crate makes holes, keeps their entries and tells them.
- **Members read each other through facts of the block**: the block's
  try tells each member's `Signature` and `Body` once its attempt has
  ended, every hole read through (`block.rs`); the checker's readers wait
  on them (`luminus_checker`, `member_facts.rs`).
- **A member's attempts** ask the checker's questions of terms with no
  hole where they can: a body is defined against its signature as told,
  and a definition that writes no type has its body inferred in its
  signature's attempt, then defined as read through. The engine keeps no
  answer of a run that made a hole, so a question asked again of a hole
  reads its node again (`block.rs`).
- **A hole** is made inside the attempt that decides it, by `made`, with
  what it is (`Hole`) as its description, which the engine keeps beside
  it and reads back (`entry`): it lives and dies with the hole. A type
  hole is made first, and names what the hole it types stands for. A
  question of a node carries the entry it was asked with (`NodeTerm`).
  Only the rule for `Unify` tells a hole a term, and the rule for
  `Prune` the hole it prunes.
- **The forms of the syntax** are rules for `NodeTerm`, each in the
  feature of its form, one layer each: the form, and a new hole for each
  part.

The tests are unit tests on terms written by hand into the store that
grows (`tests.rs`).
