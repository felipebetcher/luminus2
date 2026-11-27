# Unit 52: conversion as one run of the machine

## What it stands on

- `luminus_kernel/src/rules/convert.rs`: `compare_pairs`, the loop of
  turns of one pair asked, and `compare_heads` with its `Next` (an
  answer, or the next pair of the same turn, which makes the last field
  a loop); every other comparison of several pairs recurses through
  `compare`, `compare_towards` and `Check::nested` (`GrowingStack`).
- `undecided.rs`: `Conversion`, `Difference` (`No`, `Beside`), `and`,
  `ends`, the blocked pairs in the region.
- `answers.rs` and the readings of `value.rs`: a pair found equal is
  kept with `reads_since(start)`, a span of what the region noted; a
  turn's difference rests on its own reading (`different_after`).
- `level.rs` `levels_aside`, `state.rows_in_work`/`rows_depth`, the
  trials (`trial`, `give_up`, `passed_over`).
- `evaluate.rs`: the machine (`Pending`, `Opening`, `keep_step`,
  `keep_weak_head`) and `collect.rs`.

## What it adds

1. **Conversion's machine** (`convert.rs`). One loop over a stack of
   frames in the heap, as evaluation's `Pending`. A frame is either a
   turn (the pair asked, its key, where its reading began, the turn
   around it) or a comparison of several pairs that holds its cursor and
   its answer so far: the arguments of two calls, the binders and the
   result of two function types, the fields under eta, what two `match`es
   read, their arms, the parts of two casts, the sides and the rows of
   two equalities, the levels of a spine. What is done with an answer
   once it comes is the frame's resume: `and` and `ends`, a trial given
   up, `rigids_one` after the arguments, the kinds after the binders,
   levels set aside, a row in work. A step answers its turn, goes on to
   the next pair of the same turn (the tail, as `Next::Pair` is today),
   or pushes a frame and asks a pair. The entries (`conversion`,
   `conversion_fit`, `blocked_beside`, `as_written`, `atoms_compared`)
   each start a run. Where a run is refused, the state a frame sets
   while a pair below it runs (the turn, levels aside, the rows in work)
   is put back to what it was at the entry.

   The order is depth-first, the order of the recursion today. So a
   pair's whole comparison lies between where its reading began and its
   answer. A reading stays a span of what the region notes, and the turn
   frame holds "this answer goes to key k" (`first` and `start` of
   `compare_pairs` move there). An order that interleaved the pairs of
   two turns would put one turn's reads into the other's span: an answer
   kept with too much, and a difference blocked on an unknown it never
   read. That is why the machine is a stack.

   What refuses the defect written again: a step that compares a pair
   by calling an entry of the machine would nest. A line of `DECIDERS`
   allows the call of the entry only in the entries
   (`luminus_cli/tests/structure.rs`).

2. **A step for each frame.** A turn spends a step today, but a level
   of a spine and a pair of a comparison of several spend none, so a
   walk repeated at each level escapes the bound of steps. Each frame
   resumed spends one. Every count of steps moves, and no answer does: a
   limit only refuses, and no test reads a count of steps as it stands.

3. **The order of the pairs as a tuning.** `Tuning::pairs`: the pairs
   of a comparison of several are taken first first, or last first,
   where none reads what an earlier one gave. A binder's type reads the
   variable of the binder before it, so binders keep their order. Equal
   and apart must not move with it, and what is blocked may. The net of
   tunings checks every program again under it and compares the
   reports.

4. **The halving** (`evaluate.rs`, outside conversion). Measured on
   `down(4000, power_of_two(4000))` by halvings down to `1`: refused
   under 1 MB and accepted under 2 MB, compared with `1` or read
   through a `match` to a `Bool` alike. `power_of_two(4000)` alone fits
   in 200 KB. Two things keep the halves:

   - conversion asks the reading of numbers first, and the reading
     opens a value one step at a time (`reading.rs`, `opened_value`);
   - even in one run to the weak head, an opening keeps each step in
     the cell of the step before it (`Pending::Opening`, `keep_step`).
     Every call of the recursion and the argument it holds stay
     reachable from the first until the opening ends.

   STG's update frames, Rocq's `Zupdate` and Lean's cache of `whnf`
   keep the weak head of the term asked and no step between. I will
   change what an opening keeps so that a step it passes through is
   held by nothing, measure the peak at two sizes, and say the result
   in my report.

## Rows

- `depth.rs`, `a_value_nested_through_its_first_field_is_compared_with_another`:
  100,000 deep, on the smallest stacks as each depth test is.
- The halving: a program at a fuel and at twice it, under a `space`
  bound that the quadratic hold passes and a linear one does not.

## Research (read in the sources)

- Lean 4 kernel (`type_checker.cpp`): `is_def_eq_core` recurses, and is
  bounded by `check_system` and the recursion depth, which throw past a
  limit. Lazy delta is a loop (`lazy_delta_reduction`). The cache of
  equal pairs is kept on success only, post-order, and there is no undo:
  the kernel has no unknowns.
- Rocq (`kernel/conversion.ml`): `ccnv`/`eqappr`/`convert_stacks`
  recurse on the OCaml stack. The stack of a value is a zipper, and
  `cmp_rec` compares from the outermost elimination inward. There is no
  pair cache; `NotConvertible` is caught at the speculative `FFlex`.
- Agda (`Conversion.hs`): `compareElims` recurses under `catchConstraint`,
  which turns a blocked comparison into a constraint and goes on; the
  constraints awake are a flat loop.
- smalltt (`Unification.hs`): `Rigid`/`Flex`/`Full`, all recursive.

None runs conversion as a loop over frames. What I take: the post-order
store of a pair found equal (Lean), which here is the turn frame
answering; the speculative try with its undo (Rocq's `try … with`,
smalltt's `Flex`), which here is the trial a frame holds; going on past
a blocked pair (Agda), which exists. The loop itself follows
evaluation's machine here and Rocq's `knh`/`knr` over a stack of
eliminations.

## What I will name at the end

What the depth of the thread's stack still follows: a question
conversion asks of another rule, which may compare again (a cast opened
by its rules, the type of a value that waits, the walk of `OneValue`,
the row of an equality), each with the program that shows it.
