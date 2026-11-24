# `one_head_parts_one` misses three premises

**Statement.** `one_head_parts_one` (`EngineStatements.v`).

**Counterexamples.**
- The class met a conflict. The search's D2L (`search/holes.ml`), run
  with `./holes.sh D2L`, explaining: two rules decide one decided hole
  of the block to `List(Nat)` and to `List(Bool)` in the block's group
  `[1]`. The second decision meets the first (`two_decisions`);
  explaining, the conflict is kept in the block's work, and `decided_in`
  adds the second decision to the layer all the same (`kept_too`)
  without meeting it. The class holds both values, no equation task
  runs, and `Nat` and `Bool` are two classes. The search printed:

      BROKEN one_head_parts_one, in D2L. ...
        group [1], in:
          class of ?0![103 ?0[0 0]] in [1]: (7 3), (7 ?(0![103 ?0[0 0]].7.0)), (7 4)

- The view has failed. The search's D2La: the same inside an attempt,
  explaining. The second decision fails the attempt (`met_conflict`
  marks no class outside a block's work), and `kept_too` adds it all the
  same. The search printed:

      BROKEN one_head_parts_one, in D2La. ...
        group [4;0;1], in:
          group [4;0;1] up [1] frame main failed binds ...
          class of ?0![103 ?0[0 0]] in [4;0;1]: (7 3), (7 ?(0![103 ?0[0 0]].7.0)), (7 4)

- The class holds two heads, or one head over two numbers of parts. The
  language may take two heads as one, and `TwoHeads` faults only where a
  read by head reads the class; or take as one a head over different
  numbers of parts, which `heads_in` counts as one head. The class's
  canonical member is then the least of all its values (`canonical`), a
  value of head `h` told into the class meets only that member, and the
  language's equation of the two accepts without telling their parts. So
  `h(p)` and `h(q)` stand in one class with `p` and `q` apart, where no
  task runs. The search's language refuses two heads over parts and one
  head over two numbers of parts, so no state it reaches is of this
  kind.

Running, with a class of one head, D2L and D2La fail the group at the
second decision and add nothing.

**Cause.** 5, a premise missing. It comes from 13 and 17: a class that
met a conflict, and explaining a group that failed, take in what is told
of them and meet it no more (`absorbed`, `kept_too`); every read by head
or decision of such a class waits for ever, and nothing inside a failed
group is read. A read by head reads a class of one head, of one number
of parts.

**The fix it proposes.** No change to the engine. The statement takes
three premises in `g`'s view: `g` has not failed (`failed_at s g =
false`); the class met no conflict (`marked s g (OfValue v) = false`);
and every value of the class with a head has `v`'s head and as many
parts. With them the statement holds on every state of the search,
running and explaining: 66,169 checks. `one_head_parts_one_given`
(`necessary/Classes.v`) states it so.
