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

1. **One meaning for each code**: `tests/diagnostics.rs`, every
   `LUSnnnn` of the prose of `language/` is a row whose sections stand
   around it. In the queue with step 4.
2. **A mark reads `data`** (landed, `8a9eafd`).
3. **The printer, LUS2001 both sides, LUS2002 its binder** (landed,
   `d984b15`). `Run::fitted` tells the elaborator the two types the
   kernel's `fits` refused.
4. **Messages as data** (in the queue, `cd81ad1`): LUS2014, LUS2015,
   LUS2024, LUS2029 (`StuckAt::Call`), LUS3001, LUS3006, LUS3008 (goal,
   what asked, every atom, hypotheses read, the product broken),
   LUS3002, LUS3007, LUS4003 (`Fault::type_`, the ghost class), LUS4018,
   LUS4019 (where each part went).
5. **`luminus dump core`, LUS2021 "write `y` here"** (built, next to land).

## Left to a later unit

- Every error of a definition, one per statement (the design is in the
  report of unit 22): a failed statement's flow is not known, so the
  count and the tokens after it are not read.
- From phase 33: the class a declaration owes blamed on its own member;
  LUS2024 where LUS2025 is given for a type that reads a value decided
  late; LUS2053 asked of a default on a constructor's field.
- A call of a loop that does not fit its telescope is blamed on an end
  of the `match` (`tests/loops/telescope.lus`), not on the call: the walk
  of the loop keeps no record of which call fixed the types of its
  written variables. The message now tells the two `i` apart (`i✝`).
- The printer names a field read off a value whose type is not at hand
  by its number, and a branch of a `match` by the number of its
  constructor.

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
