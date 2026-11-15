# Unit 10b: a mention instantiates the levels its member reaches

## What was found

The diagnosis of unit 10 is half right. A mention does not instantiate
every level of its block: a level under a mention is a path, named only
where a rule reads it (`luminus_kernel`, `level.rs`), and two mentions
made one tie only the paths named so far (`facts.rs`, `Facts::one`).
What leaked was one question asked of the whole block:
`Block::has_levels` was "the block writes a site that is no constant",
and it counted every site, those the block's check writes beside its
terms among them: each stated read (`Block::rules`) and each value a
proposer offered and did not write (`member_at`). So a block whose
terms write no level, but whose check read a rule lemma, `pack`, a word
of `rep` or `layout` of a polymorphic block, had a level; every mention
of every member of it wrote a site, two mentions of one member were two
terms, and only `Run::one` could make them one.

Shown on a probe and kept as a family of the measurements: a definition
`g` whose check reads the rule `add_zero` (through `Computes`) and whose
terms write no level had `has_levels() == true`; each block that called
it twice wrote two sites for it and held two mention nodes apart by
their site only.

The failing state unit 10 met (a `mend` refused in
`tests/memory/binders.lus`) is on no commit: `main`, the commit before
its fix and `main` with `layout` read at a site all pass the 343
programs. So the rows are the structure's, not a reproduction.

## The structure

- What a mention reads of a block is what the terms of its members
  write, and the paths under those. A site only the check of the block
  writes is the block's own: no mention reads it, but through a fact
  that ties it to a site a term writes, and that fact names its path
  under the mention as any other.
- `Levels` keeps a place for each site a term of a member writes and
  none for any other (`places: Vec<Option<Place>>`, from the one walk
  that finds variance), and whether one of those is no constant
  (`Levels::has_levels`, found once when the table is made). The kernel
  makes the places itself (`Recorded::state`), so nothing of it is the
  proposer's word.
- `Block::has_levels` reads it. A mention of a block with none writes no
  site, so two mentions of one member are one term, shared, compared by
  identity (`mentions_one`).
- Every stated read is at a site where the block read has levels, by one
  rule. The exception unit 10 made for `layout` goes.

So a new kind of stated read, or anything else the check writes beside
the terms, cannot add a level to a block's mentions: the reach is the
walk of the members' terms, and nothing is listed by name.

## What was weighed

- **Lean 4.** A constant carries one list of universe parameters, and
  every declaration of a `mutual` block must have the same list. A
  mention writes the whole list. Here that is a mention of a member of
  an n-member block writing n levels: the family "a block of many
  members" would be O(n²) sites, and a level only a stated read writes
  would be in the list, which is the defect.
- **Agda.** Levels are terms, quantified per definition, and a mutual
  block may use its members at other levels (polymorphic recursion).
  Per member, but someone writes the levels; inferring polymorphic
  recursion is undecidable in general (Henglein 1993; Kfoury, Tiuryn
  and Urzyczyn 1993). Here a mention inside a block stands at the
  block's levels, as in Lean and Rocq.
- **Rocq.** A polymorphic mutual inductive shares one universe context.
  An opaque polymorphic constant keeps the universes only its proof
  names private: checked once with the constant, and no part of its
  instance (Sozeau and Tabareau, ITP 2014; `Opaqueproof`, private
  universes). That is what is taken, for the sites no term of a member
  writes.
- **Sozeau and Bezem (2025).** A variance for each level of each
  definition, so that two applications compare only the levels that
  matter. Here variance is found per site of a block by one walk
  (`places`); per member it would be finer for a site one member writes
  and another reaches. No program measured needs it: the paths are
  lazy, so a tie costs only the levels read.
- Cost of what is built: O(the sites of the block) once, when the table
  is made; O(1) at each mention.

## Mechanisms it stands on

`luminus_terms/src/levels.rs` (`Levels`, `Place`), `block.rs`
(`has_levels`), `luminus_kernel/src/rules/level.rs` (`places`,
`mentions_one`, `instance_of`), `oracle/facts.rs` (`Recorded::state`),
`writer/builder.rs` (`state_read`), `writer/writes.rs` (`member_at`),
`luminus_elaborator/src/elaboration.rs` (`stated_read`, `Run::stated`).
What changes for others: `Levels::new` takes `Vec<Option<Place>>`, and
`Levels::places` gives it; `has_levels` is read once a block states its
levels. Unit 25's `Stating::Instance` reads at a site by the same rule.

## Rows

- A program for each stated read whose block has levels (a rule lemma,
  `pack` and `unpack`, a word of `rep`, an instance of a judgment,
  `layout`), read at the end of a block and in its middle, its block
  called twice where the two calls must be one: `tests/levels/`.
- Two calls of one member of a block that has a level only another
  member writes, shown one.
- The measurements, before and after, in `levels.md`; the family of a
  block whose only site is a read asserts that no mention is apart by
  its site.

## Measured (`elaborator.rs`, sizes 8, 16, 32, what the family adds)

| Family | Sites before | Sites after | Apart by site only, before, after |
|---|---|---|---|
| The five families of `levels.md` | unchanged | | unchanged |
| A block of many members, two calls of each one | 56, 112, 224 | same | 26% to 28%, same |
| Uses of a block whose only site is a read | 25, 49, 97 | 9, 17, 33 | 22% to 24%, 0% |

In a block of n members each with a level, a use costs the same 7 sites
and 4 links whatever n is.
