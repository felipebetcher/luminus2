# The diagnostics

An error or a warning as data, and how one is written. Nothing here knows
a token, a term or a rule: whoever finds an error makes the diagnostic.

- `code`: the codes, each once, in one table: its number, whether it is an
  error or a warning, what it names and the sections of its rule. A new
  code is one row. A number is never used again.
- `diagnostic`: `Diagnostic<Place>`, with its `Message` (a template and
  the values it names), its notes, the edits of its fix and the one
  section of its rule its maker found it by (`found_by`), which a code
  of several sections needs. The place is
  the holder's; `Location` is the bytes of a file of the run.
- `source`: what a writer reads of the files of a run.
- `text`, `json`: the two written forms of `language/errors.md`.
- `fix`: `FixRound`, the fixes that are applied together, in the files
  the round may write.

The text of a message is with the code that finds the error, as a
template, never here. Whatever a message names is a value of its
`Message`, never a text formatted into the template.

A test is in `tests/diagnostics.rs`. One holds every section a code names,
and every `"file.md#anchor"` a source of the compiler writes (the section a
LUS9004 names), against the headings of `language/`. Another holds each
code the prose of `language/` writes to one meaning: it is a row, and a
section its row names stands around it.
