# Unit 34, reopened: decided equality and the rules with a condition

## The fact, in counts

The equation of `frozen_address` (`tests/constants/checker_memory_bytes.lus`,
with the slot mended back) is

    Equal(value_at(Pointer(u16), bytes_of(value_at(u64, bytes_of(where)))), where)

four `retype`s in a row. It is not proved in a plain function either, with
nothing else in scope: the scope is not what differs. What differs is the
depth of the term. A plain function `f(where: Pointer(u64))` whose goal is a
chain of `n` calls of `bytes_of` and `value_at(T = u64)` over `where`, checked
with `--budget splits=100000`, counted at `conditional::steps` on `main`
(`876a9df0`):

| n | instances tried | values visited |
|---|-----------------|----------------|
| 2 | 6               | 79             |
| 3 | 28              | 314            |
| 4 | 281             | 2042           |
| 5 | 1479            | 13148          |
| 6 | 15385           | 103642         |

Each instance spends one question of the budget `splits` (64), so `n = 4`
passes it in a plain function as in `frozen_address` (65 tries there, 486
values visited). Before unit 34's steps (`fe3e1b86`, the call a rule
stepped and the right side read in place), the same goals were not proved
at all (LUS3002) for `n >= 2`: the steps visited no value a rule made.

## The algorithm, as it is on `main`

1. The arithmetic first (`decided.rs`): its atoms walked by
   `conditional::steps`, each instance a hypothesis, read again until no
   instance is new.
2. Then the closure (`equality.rs`, `closure`): `conditional::steps` over
   the sides of the goal and of every equation in scope, then the
   congruence closure of Nieuwenhuis and Oliveras over the hypotheses and
   the instances, exchanged with the arithmetic (Nelson and Oppen) until
   nothing is new, then cases on top (`cases.rs`).
3. `steps` is a worklist over values, not over classes. A rule is found by
   the kernel's discrimination tree on the head (indexed, not tried at
   every node), but matched syntactically: a nested pattern
   (`retype(V, retype(U, at))`) matches only a value written so. To match
   after an inner rewrite, unit 34 made each instance's right side be
   written into every call that holds its left side (`read_in_place`), and
   each such call visited in turn. Over a chain of `n` calls with a rule at
   each adjacent pair, that writes every way of rewriting the chain: the
   values grow with the number of rewrite sequences, not with the term.
   Values that differ only at a proof (`fits`) are distinct values, so the
   same call is visited and matched several times (three times for
   `retype(Pointer(u16), retype(Array(Byte, 8), where))` in the trace).
4. It ends at a fixed point of the values visited, or at the budget: each
   instance spends a question of `splits`.

The narrowing ("taken only where a rule of computation steps the call")
is not what lost the proof: the procedure is complete for these rules.
It is that its cost is exponential in the depth, so the budget refuses.

## The structure

Matching modulo the classes (E-matching, de Moura and Bjørner 2007; egg,
Willsey et al. 2021): the values are interned once as the closure's nodes,
a node equal by its shape modulo the propositions it holds is one node,
and the discrimination tree reads, at each position where its pattern
asks a call, every member of the class there. An instance is an equation
given to the closure, tried once for each rule and the classes of the
values it binds. The rounds go on until no instance is new: a fixed
point. Nothing is written in place: the class of a call holds its right
side, and the tree meets it there.

- Kernel: `Check::conditional_matches` takes the classes (data, a table
  from a value to the members of its class), and `match_node` reads each
  member at an applied position.
- Elaborator: one function matches the rules over a reader of the
  closure, used by the closure's exchange (`equality.rs`, `exchanged`) and
  by the arithmetic's steps.
- A test in counts: the chain above at a depth and at twice it, the
  instances tried within what the module states.
