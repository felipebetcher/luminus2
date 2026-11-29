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
- The count of programs written to break a guarantee where two rules meet,
  and of those that showed a defect. A program counts once, under the
  guarantee it attacks; one that the text accepts counts under the part of
  the text it is for. "Defects" are those the compiler had, not the
  programs refused for a reason the text gives.

  | Guarantee or part | Tried | Defect | What |
  |---|---|---|---|
  | No read out of bounds or of a cell not full | 8 | 1 | a path read of a cell not full says LUS2001, not LUS4005 (checker) |
  | No overflow | 12 | 0 | |
  | No token lost or used twice | 58 | 0 | |
  | No cell ended twice, no `Access` past its cell | 5 | 0 | |
  | Code ends | 10 | 0 | |
  | Every wait outside `unbounded` code returns | 4 | 0 | |
  | Nothing proves `Empty` | 31 | 3 | `.Class` taken apart by unification; two quotient types, and two applications of an indexed `type`, made equal by their field types |
  | A tracked function to a proposition (item 1) | 20 | 1 | a hole of a tracked function type was written erased |
  | Accepted: what a proposition holds | 3 | 1 | a field of an objective type that is no parameter was LUS2047 |
  | Accepted: patterns, defaults, loops, lambdas with tokens | 6 | 0 | |

