# Unit 22: the printer and the messages

Rows: a7.32 to a7.35, a1.31 to a1.33, a3.45, a5.11, a6.8, a6.19, a6.34,
a6.36, a6.38; from unit 7 the `ghost type` with no bytes; from phase 33
the class blamed on its own member, LUS2025 against LUS2024, LUS2053 of a
constructor's field; and the test that holds each code to one meaning.

## What stands on main and is used

- `luminus_diagnostics`: `Code` (one table), `Message` (a template and
  its `data`), `Diagnostic`, the text and JSON writers. A message names
  each thing as a value of its `data`, never formatted into the template.
- Kernel `writer/quote.rs`: a value written back as a term of the builder.
  The printer reads terms, so a value reaches it through quote.
- Elab `names.rs` (`Names`, `Module`, `Program`): what a file binds and
  what each module holds. The printer resolves a name from here.
- Elab `elaboration.rs` `blame`: a kernel refusal to a diagnostic. Elab
  `logs.rs` holds the diagnostics of a block (unit 11).
- The runner's marks, `luminus_cli/tests/runner/mod.rs` `marks`.

## Why the messages say nothing today

- A kernel refusal is a bare `Wrong`, `Copy`, with no data. `blame`
  turns `Wrong::Mismatch` into LUS2001 with an empty message: what was
  compared is gone. `Refusal::Stuck(u)` holds the unknown, and `blame`
  drops it.
- There is no printer of a term, so no message can name a type.
- No test reads `data`, so nothing holds a message to what its section
  says it shows.

## What is built, in landing steps

1. **One meaning for each code** (built, `ba577b5`).
   `tests/diagnostics.rs`: every `LUSnnnn` the prose of `language/`
   writes is a row of `code.rs`, and a section its row names stands
   around it. A code span or a fenced block is an example and is not
   read. The rows gain the sections that state their cases (LUS2001 is
   written in ten). It passes once unit 8's rows LUS2058 and LUS2059
   land, and lands after them.
2. **A mark reads `data`.** `//~ ERROR LUS2001 expected="u32"
   found="u64"`: each `name="text"` after the code is a field of the
   diagnostic's `data`, compared as `Value` writes it. Fields not named
   are not compared, so the template stays free and a message may name
   more. `Value::written` becomes public for it. `tests/CLAUDE.md` says
   so.
3. **The printer, and the two sides of a mismatch.**
   - `luminus_elaborator/src/printer.rs`: a term of the builder or of a
     frozen block, written as `errors.md`, Terms says, resolved where
     the error stands: a name the file binds bare, one of a module the
     file binds behind that name, any other behind the module's whole
     path; an operator where one stands for the call; a constructor
     `.name` where the term around gives its type, `Type.name`
     elsewhere, "the constructor of `T`" with no name; a literal as its
     number; an unknown as `_`; binders left out by the source
     (implicit, `= _`) left out (syntax.md, Messages). The names of
     members of other modules come from one index, made the first time
     an error of a file names one, and kept for the file. O(the term)
     per print, plus that index once.
   - LUS2001 names both types: written where the elaborator holds them
     (`unify.rs` `compare`, `expression.rs` `fit_or_cast` and
     `checked`), and where a kernel rule refuses inside, from the two
     types `Check::fits` tells its run (`Run::fitted`); `Refusal` keeps
     its shape. Where the two print the same, the first argument that
     differs, by name. `data`: `expected`, `found`, and `argument`,
     `expected_argument`, `found_argument` where they print the same.
   - LUS2002 names the binder its unknown stands for: "cannot infer
     `T`; write `T = ...`" (syntax.md, Application).
   - `luminus dump core FILE`: each definition of each block as the
     printer writes it, every call by its name and every constructor with
     its type before the dot (a mode of the printer).
4. **Each message its section names.** Each a program in `tests/`
   with its `data` marked:
   - LUS2015: the literal, the type, its range.
   - LUS2021: the value unification would give, "write `head` here".
   - LUS2024: the constructors of the type; LUS2014 and LUS2024 call a
     nameless one "the constructor of `Point`".
   - LUS2029: the head that stopped it.
   - LUS3001, LUS3002, LUS3005, LUS3008: what asked for the hole (`_`,
     a binder left out, an operator, a loop's measure, a cast). LUS3001
     gives every atom of a counterexample a number, `m/n` at the
     rational sort, and names each hypothesis read; LUS3008 the product
     it breaks; LUS3002 the two normal forms and the first place they
     differ.
   - LUS3006: the `Mask` reached and where. LUS3007: the token and
     where it stands.
   - LUS4018: the request and the candidates read. LUS4019: where each
     part went, and the token that does not split.
   - A value of a `ghost` type where a value that runs is asked names
     the class of the type and why: `type { First, Second }` with no
     mark is `ghost`, and `free type { ... }` has bytes.
   - The class a declaration owes, blamed on its own member; LUS2024
     for the fault LUS2025 gives today where a type reads a value decided
     late; LUS2053 asked of a default on a constructor's field.

5. **Every error of a definition.** `errors.md` keeps one error per
   top-level definition. The rule becomes one per statement, after
   Lean's recovery: a failed statement binds its names to nothing, and a
   later statement that mentions one is not checked, as `not checked:
   NAME (mentions NAME)` works at the top level. It changes the marks of
   programs with two errors in one body, so it comes last.

## What others call, and who hears

- `Run::fitted` is a new hook of the kernel's `Run`, with a default.
- The printer (`printer.rs`) is what every later unit writes a term of a
  message through: `print(check, term, at) -> Value`.
- The mark `name="text"` is for every unit that adds a message.
- The rows of `code.rs` named more sections; a unit that writes a code
  in a new section of `language/` adds that section to its row.

## Open

- Whether LUS2001's rows should name every section that writes it (ten
  for LUS2001) or the text form should print only the section where the
  error was found. Today a diagnostic prints its code's sections.
