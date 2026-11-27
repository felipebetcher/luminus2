# Unit 52: conversion as one run of the machine

Not finished: the first row stands, the second (the halving in bounded
memory) does not.

## What stands

- Conversion is a machine with its stack of rests in the heap
  (`convert.rs`, The machine). The value nested through its first field
  is checked 100,000 deep (`depth.rs`). The nested conversion was held
  against it under every tuning on every program before it went.
- Two `match`es of two terms met again inside their own branches are not
  one (`theory.md`, Propositions; `matching/waiting_errors.lus`, `twins`).

## What is left: the halving

`halved(4000, power_of_two(4000))` down to `1` holds about 2 MB, 600 KB
at 2,000 bits: the square of the bits. Two things keep every half:

1. The steps of the recursion `halved(k, half(n))` are kept, each in the
   cell of the step before it (`keep_step`), from the neutral the opening
   began at, until the opening ends; each step holds its arguments.
2. The argument `half(half(...))` is a chain of calls, each a neutral
   that keeps its argument after its cell holds its number: a comparison
   as written may still compare it by its arguments.

Tried, measured, and set aside in this session (the patches are not
kept; this says what they showed):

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

What I would do next: decide when a computed call may stop keeping its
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

## The questions of the brief

- The depth of the thread's stack no longer follows the depth of two
  values compared. It still follows a question conversion asks of
  another rule that compares again: the class of a type (`single`,
  `walk`), the type of a value that waits (`type_of_waiting`), a cast
  opened by its rules (`compared_step` through `cast.rs`), the row of an
  equality (`row`), each through `Check::nested`, and the comparison
  tried as written and the sides read again from rows, one run inside a
  run each (`RECURSIONS`).
- Interleaving does not happen: the stack is last in, first out, so a
  reading is a span and the turn holds its key. The order is the rule's,
  not a tuning: the pairs of a comparison of several are a telescope.
  Taken last first, `a: u8` was compared with `natural(a)` and ran to the
  bound of steps, and the twins above showed up.
- A level of a spine walked spends a step; counts move only where spines
  are compared, and no program of `tests/` met a bound for it.
