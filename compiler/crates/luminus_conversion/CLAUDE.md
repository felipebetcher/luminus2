# Conversion

The second layer of the rules (`compiler/architecture.md`, Who runs the
rules): weak head, conversion with the pairs it leaves blocked, the
rules of computation in force, the steps a comparison opens, the
reading of numbers, and what conversion asks of a type. It is one
knot of mutual recursion: each of its parts calls weak head or
conversion back, and the measure of the call graph that cut the rules
into layers found no smaller layer in it.

It depends on `luminus_work` (the layer beneath, the block in work),
`luminus_values`, `luminus_levels`, `luminus_terms` and
`luminus_structures`. It knows nothing of the count of uses, of typing,
of a `Typed`, of a step or of a statement: those are `luminus_rules`',
which holds this layer beneath its own.

- `layer.rs` is the check at this layer (`Converting`): the answers kept
  beside the region (`memos.rs`), the comparisons and walks in work,
  the rules of computation in force and the facts about levels kept;
  its mark and rollback; the refinement in force for the extent of a
  walk (`Refined`, a setting, `luminus_structures`, `setting.rs`); and
  the traits a layer above implements, `ConvertingLayer` and `Aside`,
  whose code is the upper layer's own.
- `for_rules.rs` is what this layer offers the layers above it and no
  one else (`ConvertingForRules`): a trait that `luminus_rules` does not re-export,
  so whoever drives the rules cannot name it. A public method of
  `Converting` is one a driver may call: a rule it runs, or a read that
  makes nothing. A method only the layers above call is private to
  this crate and offered through the trait.
- `weak_head.rs`, `convert.rs`, `undecided.rs`, `spine.rs`,
  `computation.rs`: weak head, the machine of conversion, what it leaves
  blocked and the one place a fit refuses (`fitted_after`), the one list
  of the steps that open a neutral by comparing, the rules of
  computation. A question of the head of a type has three answers, the
  third the unknown it waits on as `Refusal::Stuck`, which `?` passes up
  (`settled_head`, and `settled_forced` for a callee as written); past
  it the value is `Settled`, which only those two make, with what was
  opened in its type, and the questions of the head are asked of it. A
  question a rule asks of the head of a type waits so; its one
  implementation reads a head given as a type (`known_head_of`,
  `record_read`, `equality_read`, `opened_function_read`), a `Settled`
  or a value read as it stands, which a step of a comparison reads: an
  unknown it meets is noted, and the one maker of "apart" answers
  blocked where its reading met one (`different_after`).
- `equation.rs`, `cast.rs`, `equality.rs`, `proposition.rs`,
  `checked.rs`, `addresses.rs`, `layout.rs`, `layout_node.rs`, `rep.rs`,
  `floats.rs`, `numbers.rs`, `calls.rs`: the steps a comparison opens and
  what they read: a declared function by its equation, a cast, a row of
  `Equal`, a `match` on a proof, a call the checker runs, a step of an
  address and the allocation it is of, a layout, `rep`, floats, what a type is to a number, the type
  of a call.
- `reading.rs`, `arithmetic.rs`, `atom_keys.rs`: the one reader of
  numbers, the layers of a number, and the key of an atom, which two
  atoms that convert share, so a new atom of decided arithmetic is
  compared by conversion with the atoms of its key alone.
- `telescope.rs`, `walk.rs`, `class.rs`, `built.rs`, `judgment.rs`,
  `constructors.rs`, `kinds.rs`, `level.rs`, `mentions.rs`, `unify.rs`,
  `known.rs`, `goals.rs`, `sites.rs`, `values_of.rs`: what conversion
  asks of a type and of a value: the telescope and the constructor a field
  is read through (`record_by_constructor`), the walk of a type and its
  properties, the class, what can be built, the judgments, the
  constructors of a `type`, kinds, levels, mentions, the unification of
  indices, the names the rules know, the head of a goal, a new site, and
  whether two values of a `type` are one by their constructors or by a
  relation, whose evidence (`ByConstructors`) every rule that takes
  values apart holds, and how two values of a type are one as the rows
  of `Equal` read it, all one at a proposition (`values_at`), which a
  proposer that takes values apart builds from.
