# `reads_see_the_closure`, track waits

**Statement.** `reads_see_the_closure` (EngineStatements.v): two views
that hold the same classes read the same head and settle a hole at the
same value.

**Counterexample.** `fixpoint/lemmas/ClosureCounterexamples.v`, for
every language that keeps its laws:
- `reads_see_the_closure_fails`. Root holds a hole `x` equal to `h()`
  and to `h(h())`, told in either order. `heads_in` keeps a head once,
  with the number of parts of the first value of that head the class
  lists. So `class_head` reads `(h, 0)` in one order and `(h, 1)` in the
  other.
- `settling_a_loop_follows_the_fuel`. Root holds `x = h(x)`. The second
  state holds the same equation in another group as well, which no view
  of Root reads. The two views hold the same classes and read the same
  head. `value_settled` walks down with a fuel counted on the values of
  every group of the state, so the second state settles `x` one `h`
  deeper for each value more.

**Premise missing.** No state the search reaches shows either outside a
conflict: the search's language refuses two values of one head with
different numbers of parts, and its only cycles are through a class
that holds a hole, which `cycle_in` refutes. The search now checks, on
every state of the named programs, every hole that the equalities of a
view name, in every view that has not failed, where the hole met no
conflict: its class holds each head at one number of parts, and the
walk down the parts of its values meets no value twice. This held on
50,174 checks. `reads_see_the_closure_given_holds`
(necessary/Closure.v) proves the statement under the two premises. Both
premises are properties of the closure, so they are stated of the
first state alone.

**Cause.** Two causes:
- 16: a read takes the number of parts of the head from the first value
  told;
- 10: a walk's fuel is counted on what is around it, the store of every
  group, and not on what it reads.

**Fix proposed**, for the pass that takes the premises:
- Number of parts. `heads_in` keys a head with its number of parts.
  Then a class that holds `h()` and `h(h())` holds two heads: `HeadOf`
  waits and `TwoHeads` ends the run, in every order. The premise goes.
  The other way to remove it is a law: the language's equation refuses
  two values of one head with different numbers of parts, as the
  search's language does. That law alone does not remove the premise,
  since a class that met that conflict still holds both values.
- The walk. `cycle_in` refutes every class whose value has a part that
  reaches the class, whether or not it holds a hole. Today a walk
  through classes of `Other` values that the language's equation joined
  to a head, with no hole on the way, is not refuted. With that, a walk
  that meets its class again is a conflict, which no read reads, and the
  premise is an invariant of a view that met none.
