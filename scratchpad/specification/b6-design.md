# B6: a range equal to the token only by arithmetic

The design of the fix of `failing.md`, B6. It gives another reason than
the text's: the text proves the address the same by decided equality,
whose congruence casts a later argument along the equation (proofs.md,
Decided equality), and writes no family over a pair (`failing.md`, B6).

## The cause

A request at `at_offset(at, i, count = m)` meets a token at
`at_offset(at, i, count = r)`, where `m` and `r` are one number only by
decided arithmetic (`relation.rs`, `SameNumber::ByArithmetic`).
`cut_by` (`sliced.rs`) cuts the token at the count asked, `m`. The
piece after it holds `r - m` cells, which arithmetic proves 0. But it is
a token, used once, and nothing takes it (LUS4001).

The text answers the request with the token proved the same, cast along
the equation of the two counts (tokens.md, The address; proofs.md,
Equal types). No piece is cut, so none is left.

## Why one cast does not serve

The count stands in two places of the token's type:
`Access(at_offset(at, i, count = r), c)`, with `c: Array(T, r)`. A
family over the count alone, `function (k) { Access(at_offset(at, i,
count = k), c) }`, is not well typed: `c` is an `Array(T, r)`, not an
`Array(T, k)`. The family the search writes for a cast
(`proof_casts.rs`, `family_of`) abstracts one leaf, so it cannot write
this one.

## How others answer it

VeriFast (read: `src/assertions.ml`, `match_chunk`, `definitely_equal`)
matches each argument of a chunk by an SMT query `t1 = t2`. Its chunks
hold untyped terms: `ints(p, n, vs)` asked as `ints(p, m, ?vs)` matches
where the solver proves `n = m`, and `vs` is taken as it is. Nothing is
cast, since no type depends on `n`. Here the type of the content does,
so the equation must be carried into it.

In a type theory this is transport along an equation whose motive
depends on the proof, the eliminator J (Lean's `Eq.rec`, Rocq's
`eq_rect`), with the motive over the count and the proof that it is the
token's.

## The rule

Where the count asked is the token's only by arithmetic, the token is
not cut. It is cast along `ap(F, (r, same), (m, e), (e, _))`, where:

- `e: Equal(r, m)` is the proof decided arithmetic gave;
- `F` is a function of one binder, a pair `(k: Natural, h: Equal(r,
  k))`, to `Access(at_offset(at, i, count = k), cast(Array(T, r),
  Array(T, k), ap(function (j) { Array(T, j) }, r, k, h), c))`;
- the equality of the two pairs is the tuple of the equalities of their
  fields (theory.md, Equality, a `type` written with one constructor):
  `e`, then the two proofs of one proposition, which convert.

At `(r, same)`, `F` converts with the token's own type, since a cast
along two types that convert converts with its value
(theory.md, Cast-Reflexivity). So the cast is of the token as it is
held, and its result is at the address and count asked.

`SameNumber::NotProved` keeps the cut: there the step may end before the
token, and the piece after it holds cells.

## Where

- `sliced.rs`, `cut_by`: `ByArithmetic` asks for the cast in place of
  the cut, with the proof that `same_number` found. `same_number` must
  then return that proof (`relation.rs`, `Numbers::same` keeps it).
- A writer of the family over the pair, beside `family_of`
  (`proof_casts.rs`), typed by the rules of a function type and of a
  function, as `family_of` is.
- The cast of the held token along it, as `proof_casts.rs` casts a
  token along a family.

## Size

By the reading: `same_number` with its proof, about 30 lines; the
family over a pair, about 100, as `family_of` is 50 for one leaf; the
cast and `cut_by`, about 50. About 200 lines, under the 300 of the task,
but the family over a pair is a form the checker writes nowhere yet, so
the estimate may be low.
