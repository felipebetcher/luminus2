# A long computation holds the square of its size

For the round on speed (`audit/plan/plan.md`, section 0, item 3). No
row of the language waits for it.

`halved(4000, power_of_two(4000))` down to `1` holds about 2 MB, 600 KB
at 2,000 bits: the square of the bits. Two things keep every half:

1. The steps of the recursion `halved(k, half(n))` are kept, each in the
   cell of the step before it (`keep_step`), from the neutral the opening
   began at, until the opening ends; each step holds its arguments.
2. The argument `half(half(...))` is a chain of calls, each a neutral
   that keeps its argument after its cell holds its number: a comparison
   as written may still compare it by its arguments.

Tried, measured, and set aside (the patches are not kept; this says what they showed):

- The cells of the steps an opening in work has passed, held weakly by
  the collection (a step dropped is made again where it is asked):
  answer-preserving, and by itself it does not bound the halving (600 KB
  and 2 MB). Held weakly for every young neutral rather than for those an
  opening passes, it made `depth.rs`,
  `a_function_that_calls_itself_is_run_in_a_proof`, run without end: a
  dropped step is made again at each level that asks.
- A young neutral whose cell holds a value that is no neutral written as
  that value wherever it stood (GHC's update): with (1) it holds the
  halving linear (300 KB at 2,000 bits, 600 KB at 4,000). But it changes
  what the rules see: a call is no longer there to compare as written or
  to write back in a message, and with `computing` off, `half` steps to
  `.Successor(half(...))`, so a value one call deep becomes a chain as
  deep as the number, and the walks that nest on it grew the stacks of
  the net of programs to 15 GB. A rule that changes what rules see is no
  collection.

What to do next: decide when a computed call may stop keeping its
arguments. Its arguments are read for two things: a comparison as written
(`compare_waiting`, `written_one`, at two calls of one definition), and
a term written back. Both could read the call's arguments through a
record that the collection may drop once the cell holds a value, as a
weak entry, where a comparison as written that finds them gone opens
both sides, which it does anyway when they are not one as written. That
keeps the shape the rules see (the neutral stays a neutral) and lets the
halves go. It needs the reasoning that no answer and no message moves
when the arguments are gone, and a tuning that drops them at every
collection, for the nets to check it.
