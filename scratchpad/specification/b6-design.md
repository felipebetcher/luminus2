# B6: a range equal to the token only by arithmetic

The design of the fix of `failing.md`, B6, where the text puts it: in
decided equality. It stops on a question the text does not settle.

## The cause

A request at `at_offset(at, i, count = m)` meets a token
`Access(at_offset(at, i, count = r), c)`, with `c: Array(T, r)`, where
`r` and `m` are one number only by decided arithmetic. The request's
address is a fixed argument, proved the same as the candidate's "by
conversion, then by Decided equality" (proofs.md, Fixed arguments;
tokens.md, The address). Decided equality does not prove it, so the
search cuts the token at `m` (`sliced.rs`, `cut_by`). The piece after it
holds no cell but is a token nothing takes: LUS4001. With no cut to make,
LUS4008 (`request.rs`, `decided`).

## The rule, as far as the text goes

The two `Access` types are proved equal whole (proofs.md, Equal types:
the address's type reads `T`, so the family is no type):

1. Position `T` of `Access`: `Array(T, r)` and `Array(T, m)` are one by
   congruence, since `Array`'s result does not read its count, and
   `r == m` by the arithmetic.
2. Position `at`, whose type `Pointer(T)` reads `T`: "the later argument
   of one call is cast along the equation and compared with the other's"
   (proofs.md, Decided equality). The closure reads that position as a
   cast position already (`reading.rs`, `arguments_cast`). It casts the
   candidate's address to `Pointer(Array(T, m))` and gives up: the cast
   between two `Pointer` types waits (`cast_opened`), and a cast that
   waits is no node, since its term holds a proof.
3. Position `content`, of type `Content(T)`: the request leaves it open,
   so it is the candidate's content cast along the same equation.

What step 2 needs first: a cast that waits read as a node, its proof the
`ap` of the position's family at the equation the closure found for `T`
(`congruence_of_tuple` writes that proof today for a cast that
computes).

## The question

Then the closure compares `cast(Pointer(Array(T, r)),
Pointer(Array(T, m)), e, at_offset(at, i, count = r))` with
`at_offset(at, i, count = m)`, at `Pointer(Array(T, m))`. No rule of the
text makes them one:

- `count` is a position the result of `at_offset` reads, and congruence
  is taken only at a position the result does not read (proofs.md,
  Decided equality);
- a cast between two applications of a declared former computes to
  nothing (theory.md, Cast), and `Pointer` is one.

Two answers would close it, and the text must give one:

- **A cast across a fixed position.** `cast(R(a), R(b), e, f(a))` is
  `f(b)` where the closure makes `a` and `b` one, `R` the result's type
  of `f`. It holds of every function. Its proof is the cast along the
  equality of the pairs `(a, .Reflexivity)` and `(b, e)` at
  `(k: A, h: Equal(a, k))`, whose family is over the pair: what F.8 now
  writes and checks (`tests/equality/the_equality_of_two_tuples_written_out.lus`).
- **The cast of an address is a `retype`.** Between two `Pointer` types
  a cast computes to `retype` at the second, owing `size(B) <= size(A)`,
  which equal types give. The laws of `memory.lus` then give the rest:
  `offset_zero_is_retype` and `offset_of_offset` make
  `retype(U = Array(T, m), at_offset(at, i, count = r))` the address
  `at_offset(at, i, count = m)`, under `m <= r`. It holds only of
  addresses.

The first is a rule of decided equality for every function, the second
one of memory. Either would prove B6's three programs.

## Where, once the text answers

- `reading.rs`, `arguments_cast`: a cast that waits is a node, with its
  proof.
- Under the first answer: `reading.rs`, the node of a cast whose value is
  a call at a fixed position is the call at the position cast, where the
  closure makes the two one; `proof.rs` writes its proof along the pair.
- Under the second: `cast.rs`, the rule of a cast between two `Pointer`
  types; nothing in the closure past the first point.
- `request.rs` and `sliced.rs` change nothing: the candidate is proved
  the same, so the search neither cuts it nor refuses it.
