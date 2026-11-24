# `one_head_parts_one` misses a premise: the class met no conflict

**Statement.** `one_head_parts_one` (`EngineStatements.v`).

**Counterexample.** The search's D2L (`search/holes.ml`), run with
`./holes.sh D2L`, explaining: two rules decide one decided hole of the
block to `List(Nat)` and to `List(Bool)` in the block's group `[1]`. The
second decision meets the first (`two_decisions`); explaining, the
conflict is kept in the block's work, and `decided_in` adds the second
decision to the layer all the same (`kept_too`) without meeting it. The
class then holds `List(Nat)` and `List(Bool)`, no equation task runs,
and `Nat` and `Bool` are two classes. The search printed:

    BROKEN one_head_parts_one, in D2L. ...
      group [1], in:
        class of ?0![103 ?0[0 0]] in [1]: (7 3), (7 ?(0![103 ?0[0 0]].7.0)), (7 4)

It breaks 54 of 555 checks of D2L. Running, the same program fails the
group at the second decision and adds nothing, and the statement holds.

**Cause.** 5, a premise missing; it comes from 17: a class that met a
conflict takes in what is told of it and meets it no more (`absorbed`,
`kept_too`), and every read of it by head or decision waits for ever.

**The fix it proposes.** No change to the engine. The statement takes
the premise that the class met no conflict in the view,
`marked s g (OfValue v) = false`. With it the statement holds on
every state of the search, running and explaining: 95,076 checks.
