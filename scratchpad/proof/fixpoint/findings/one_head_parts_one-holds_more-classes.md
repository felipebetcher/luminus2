# A tell misses a group inside that holds more of a class

**Statements.** `one_head_parts_one` and `one_head_parts_one_given`
(`EngineStatements.v`, `necessary/Classes.v`), and with them
`propagation_ends_alike` and `completeness`.

**Counterexample.** The search's HM1 (`search/holes.ml`), run with
`./holes.sh HM1`. Its language has a value `wrap(v)` that no head takes
apart and that the language's equation computes to `v`: conversion
with computation, which `engine-interface.md` leaves to the language.
- The block `[1]` and its attempt `[12;0;1]` each tell
  `?p = wrap(List(List(Nat)))`, the attempt first, so the attempt's view
  holds that equation twice.
- An attempt inside, `[4;12;0;1]`, tells `?a = wrap(...)` and
  `?a = List(List(?r))` before the frame joins `?a` to `?p`.
- The frame tells `?a = ?b`, where `?b`'s class holds `List(List(?s))`.

In the frame, `?a`'s class lists `wrap(...)` twice (`class_in` adds a
value once for each equation of a round that reaches it). In the attempt
inside, it lists `wrap(...)` and `List(List(?r))`. Both lists have two
values, so `holds_more` says the attempt inside holds no more of the
class, and the tell meets the class there not at all. The frame meets
`wrap(...)` with `List(List(?s))` through the language's equation, which
tells `?s = Nat`. The attempt inside then holds `List(List(?r))` and
`List(List(?s))` in one class, with `List(?r)` and `List(?s)` apart. In
an order where the attempt inside tells after the frame, the meeting
joins them. The search printed:

    BROKEN one_head_parts_one, in HM1. ...
      group [4;12;0;1], in:
        group [4;12;0;1] up [12;0;1] frame main 0 binds ?0[600 0]=3, ?0[0 0]=(7 (7 ?0[600 0])), ?0[0 0]=(wrap (7 (7 3))) made 1
        group [12;0;1] up [1] frame main - binds ?0[0 3]=3, ?0[0 0]=?0[0 2], ?0[0 0]=?0[0 1], ?0[0 1]=(wrap (7 (7 3))) made 0
        group [1] up [] block main - binds ?0[0 2]=(7 (7 ?0[0 3])), ?0[0 1]=(wrap (7 (7 3))) made 4
    BROKEN propagation_ends_alike, in HM1. ...
      one end:
        group [4;12;0;1] ... binds ?0[0 3]=?0[600 0], (7 ?0[0 3])=(7 ?0[600 0]), ...
      another:
        group [4;12;0;1] ... binds ?0[600 0]=3, ?0[0 0]=(7 (7 ?0[600 0])), ...

It breaks 16 of 2,176 checks of `one_head_parts_one`, one of
`propagation_ends_alike` and one of `completeness`. The program ends
alike in every order, refused as stuck (99), as the attempt tells `?s`,
which the block never entails.

**Cause.** New: a count read as a set. `holds_more` compares how many
values two classes list, and `class_in` may list a value more than once,
so a group inside can hold a value the view lacks with the counts equal.
The class a group inside holds always contains the view's, so "holds
more" is "holds a value the view's class does not". In the search's own
language a value no head takes apart never meets a head without a
conflict, which fails or marks the class; with `wrap`, the meeting is
the language's equation, which accepts.

**The fix it proposes.** It changes the engine. `holds_more s h c v` is
whether `h`'s class of `v` holds a value that `c` does not:

    existsb (fun u => negb (existsb (value_eqb u) c)) (values_in (class_of s h v))

With it the whole search keeps `one_head_parts_one`,
`propagation_ends_alike` and `completeness` on every check, HM1
included; nothing else it checks changes. (`sources_commute` breaks on
HM1 with and without the fix; it is the explanation track's.) The Rust
keeps, for each class, the set of groups inside that hold equations on
it, so it does not count.
