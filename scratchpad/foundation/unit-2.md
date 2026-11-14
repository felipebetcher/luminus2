# Unit 2: limits and the code of what is not built

## What is there now

- `errors.md` already says what the unit builds: LUS9002 every budget,
  LUS9003 a fault alone, LUS9004 a form not built, naming its section.
  `syntax.md` gives `budget(n)`: n times each budget of the run, on the
  definition. No chapter needs a change.
- The code: LUS9004 is missing. `not_read` (`expression.rs`) raises
  LUS9003 at 28 sites, and so do `unify.rs` (a token not searched for),
  `attributes.rs`, `meetings.rs` and `loops.rs`.
- The budgets: `Limits` (kernel) holds `steps`, `stack`, `space`,
  `unfoldings`. The checker has three constants: `PIVOTS`
  (`decided.rs`), `MERGES` and `SPLITS` (`equality.rs`). The command sets
  none. `steps` is spent per block (one `Check` per block in both runs).
- Every bound is one `Wrong::Bound`, so LUS9002 cannot say which budget
  passed or which option raises it.
- The budget of facts is already LUS9002 (`Answer::Stopped`): only the
  title of LUS9003 in `code.rs` still names it.

## The cause of the cost a7 measured

`a7/m2/budget.lus` at c = 16 and c = 22 hits two different bounds.
c = 22 passes `stack` (a value 4M constructors deep) in 16 s; c = 16
passes `steps` in 107 s (debug build). Below the bound the cost is
about cubic in the size of the value: c = 6, 7, 8, 9 take 0.35, 0.9,
5, 47 s, and the value doubles at each step.

Callgrind at c = 6: all the time is in `compare_equalities`, `rows_one`,
`telescopes_one` (`convert.rs`). `Equal(g, g)` against `Equal(g, 2g)`:

1. The sides are compared in full first: O(n), and they differ.
2. Then the rows: one constructor down, the same two `Equal`s of the
   fields, and step 1 again: O(n) at each of n levels, O(n²).
3. At each level `rows_in_work` is scanned: O(depth) comparisons as
   written, each walking two chains of constructors: O(n³).

`rows_in_work` is the cycle check of Amadio and Cardelli, for rows of
recursive *types*. Rows of values of a `type` go down a finite value
and end without it.

## The plan

1. **LUS9004.** A row in `code.rs`, rules `errors.md#errors`.
   `not_read` becomes `not_built(check, node, what, section)`; the
   section is a value of the message (`data`, for unit 22's mark), an
   anchor of `language/`. A structure test reads every `not_built`
   section against the headings, as `tests/diagnostics.rs` does for the
   codes. Each site names its section. The title of LUS9003 becomes "a
   fault of the compiler".
2. **What stays LUS9003.** A path not loaded, a block that cannot
   freeze, a term the checker's rules refuse, a certificate that does
   not decide alone: faults. `QuotientRead` (a binding by a pattern of a
   class into data, `tests/equality/quotients_errors.lus`) is an error of
   the program by `syntax.md` (A `match` on a quotient). It takes the
   code of that rule, which I pick from the table when I build. The
   test of meetings changes nothing: it already counts every new error
   as a failure.
3. **Which budget passed.** `Wrong::Bound(Budget)`, `Budget` one enum
   of the seven budgets: steps, stack, space, unfoldings, pivots,
   merges, splits. `FreezeError::TooLarge` stays LUS9002 but is no
   budget: it is the format of a block. LUS9002 names the budget and the
   option that raises it.
4. **The budgets in one place.** `Limits` gains `pivots`, `merges` and
   `splits`; the three constants go. The checker reads them from its
   `Check`.
5. **The command.** `luminus check --budget NAME=N`, repeated, names as
   in 3, as `--root NAME=DIRECTORY` is read. Lean's `maxHeartbeats` is a
   setting of the run in the same way. a7.38: a test of
   `arguments::read` and a program that passes the default and is
   refused under a smaller `--budget steps=`.
6. **`#[budget(n)]`.** Every budget is per definition, as `syntax.md`
   says ("may spend on the definition"), as Lean's `maxHeartbeats` is per
   declaration. The block states the factor of each member, as it states
   its action and its list (whoever proposes states, the kernel reads):
   the frozen block holds it beside the terms. Both runs set the budgets
   of their `Check` to `limits.times(n)` (saturating) when a member
   begins. a1.12 effect half: a program that passes `steps` by default
   and checks under `#[budget(n)]`.
7. **The conversion of two `Equal`s.** Rows are tried before the sides
   where both rows open: two sides that convert give rows that convert,
   so no answer changes, and the sides are compared directly only where
   a row does not open (a neutral, an unknown). `rows_in_work` holds
   only equalities at a sort. Then `budget.lus` is O(n) and a7.39 stands
   with c = 16. If this proves deeper than it looks, I say so and a7.39
   moves to the unit that owns conversion.
8. **a7.40.** `a7/m2/variadic.lus` in `tests/`, marked LUS9004.
9. The a3, a4, a6 "not read yet" programs in `tests/` turn their marks.

Commits in this order, each with `check.sh`: 1-2 first (the code at the
sites, which unit 22 starts on), then 3-6, then 7. Rebased on
`origin/main` before each push.
