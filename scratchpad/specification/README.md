# Specification

The round that makes the compiler accept every program `language/` accepts
and refuse what it refuses. It repairs the text where it contradicts itself,
is silent or speaks only by example; it keeps the map from the text to the
programs in the repo, checked (`luminus_cli/tests/coverage.rs`); and it
writes the programs the map lacks.

## Settled

- The text is the authority. A program states the verdict of the text,
  and where the compiler or the library gives another, the program stays
  failing and goes on `failing.md`.
- A rule is a section of `language/` or a bold lead-in in it. A program
  names the rules it is for by `//~ RULE file.md#section/lead-in`.

## Open

- `failing.md`: what fails, and where the defect is.
- A server loop (values.md, How it ends, 4) is read
  (`luminus_checker`, `servers.rs`, whose top says what was taken from
  Trillium's `Fuel(M)` and from Alpern and Schneider). Read in summaries
  and not used: Simuliris (Gäher et al., POPL 2022) and Abate et al.
  ("Preserving Separation Logic Specifications through Compilation"), on
  stuttering in a simulation; Lawyer (Iris, OOPSLA 2026), liveness from
  obligations in a logic, not read. A server loop where nothing runs is accepted as anywhere: each external
  that makes an observable event is an action, which stands nowhere
  nothing runs, an assumption of the library stated in library.md, The
  trace (decision 16). `read` and `recv` of `system.lus` write an event
  where they fail (`failing.md`).
- Names of the library that are abbreviations, to rename once the branches
  are one, not before: `alloca` (to `frame_array`), `BoundedRep`,
  `FilledRep`, and whatever a sweep of `library/` finds. The comment at the
  top of `memory.lus` still says `alloc` and `free`.
- The count of programs written to break a guarantee where two rules meet,
  and of those that showed a defect. A program counts once, under the
  guarantee it attacks; one that the text accepts counts under the part of
  the text it is for. "Defects" are those the compiler had, not the
  programs refused for a reason the text gives.

  | Guarantee or part | Tried | Defect | What |
  |---|---|---|---|
  | No read out of bounds or of a cell not full | 9 | 1 | a path read of a cell not full says LUS2001, not LUS4005 (checker, listed) |
  | No overflow | 11 | 0 | |
  | No token lost or used twice | 60 | 2 | `checker_heap()` where code runs gave a `Heap` from nothing (fixed); a key of a token type is not counted in its body (no caller can give one now) |
  | No cell ended twice, no `Access` past its cell | 10 | 2 | an address of the checker's memory reached code through a call (fixed); a read through a field address after the tag is rewritten faults, LUS9003 (checker, listed) |
  | Code ends | 10 | 0 | |
  | Every wait outside `unbounded` code returns | 4 | 0 | |
  | Nothing proves `Empty` | 33 | 3 | `.Class` taken apart by unification; two quotient types, and two applications of an indexed `type`, made equal by their field types (all fixed) |
  | A tracked function to a proposition (item 1) | 20 | 1 | a hole of a tracked function type was written erased (fixed); the text let a binder of one value by eta be left out |
  | Accepted: what a proposition holds | 3 | 1 | a field of an objective type that is no parameter was LUS2047 (fixed) |
  | Accepted: patterns, defaults, loops, lambdas, modules | 12 | 0 | |

  Of 172 programs, 10 showed a defect: about one in seventeen, one in
  eleven of those that attack proofs. The defects of soundness sat where
  `Equal` reads a `type` (its rows, unification of its constructors) and
  where the checker's computation meets code that runs; none in the count
  of uses, the arithmetic or termination, which the suite already
  crosses most.

  Second round, on the two places the first round found its defects of
  soundness. Its brief was then narrowed to them: the hunt in the rest
  goes to a session of its own.

  | Guarantee or part | Tried | Defect | What |
  |---|---|---|---|
  | Nothing proves `Empty`: two types of one former, quotients, unification | 12 | 1 | `Equal` of two types of one former whose sort is a `max` of two fields, `Pair(A, B)` or `Equivalent`, was LUS2006 (fixed, 241f4075c); the rows now hold indices and relations (9a07d620d) |
  | No token lost or used twice: the checker's memory and constants | 14 | 4 | a tracked function gave the checker's `Heap` to code; a call through a checker function value the program holds was accepted though nothing computes it (both 6b4b80800); a key of a type used once, and a generic key at a used-once instance, copied the value into every call (20e5b7c6d, bd5e0df39) |

  Of 26 programs, 5 showed a defect, 3 of them of soundness: one in
  nine. All three where the checker's computation meets code that runs,
  none in `Equal`, whose structure the first round's three had already
  shown wrong and this round replaced.

  The second round on nothing proves `Empty` alone, where two rules
  meet. A program counts once, under the ground it attacks.

  | Ground | Tried | Defect | What |
  |---|---|---|---|
  | Universes and levels | 9 | 1 | a `type` written in a body given as the `Type` of its own field: the fact `sort <= field` was dropped as trivial, and Russell's paradox stood (9a5e7e6a4); the same skip in the walk of a block's sorts (bc666750b) |
  | `Equal` and casts | 16 | 0 | text: theory.md made a declared former injective, which with irrelevant levels and `classical.lus` is Hur's argument; the compiler took none apart (7fe846427) |
  | Propositions | 10 | 1 | a `proposition Type` binder filled by unification with `Natural`: the class was judged in a check asked aside and taken back with it, so `Equal(0, 1)` stood (4092dc623) |
  | A `match` with no branch | 4 | 0 | |
  | Inductive types | 19 | 1 | `Self` as `left` of `Equal`: positivity read a parameter of another `type` by its fields alone, not its indices, and `Equal` at two propositions is a pair of functions (f6fdadbea) |
  | Quotients | 8 | 0 | |
  | `classical`, `choice`, `external` | 4 | 0 | |
  | Failed definitions, holes, rules | 3 | 0 | |
  | The search and its certificates | 2 | 0 | decided equality proposes injectivity and disjointness of the constructors of a proposition; the rules refuse with the wrong codes (listed) |

  Of 75 programs, 3 proved `Empty` and were accepted: one in twenty-five.
  Each was a rule that skipped what it should ask: a copy of a reading
  that drifted (positivity), a fact taken for trivial by its ends
  (levels), and the faults of a check asked aside taken back with it
  (classes). None in `Equal`'s rows, which the second round rebuilt.

