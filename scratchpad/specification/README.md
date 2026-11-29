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
- `disputes.md`: verdicts of the theory the text does not settle.
