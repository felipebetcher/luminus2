# Unit 1: attributes and the grammar

The plan of the unit while it runs. Rows: a1.1, a1.2, a1.5, a1.6 with
a3.2, a1.10, a1.11, a1.12 (its argument half), a7.36; defects a1 4, 5
and 7.

## What changes in the plan

- **a1.2 is LUS2011, not LUS0001.** The map was cut at `0023f25`, when
  the text gave no code. `syntax.md` at the head of `main` says it:
  "`.break` stands only after the name of a loop, called. After anything
  else it names a field that does not exist, LUS2011, as `break` is the
  only field of a loop's name." So the parser keeps reading `.break` after
  any operand (it is a field step), and the elaborator, where the operand
  is no jump, says LUS2011 in place of LUS9003 "this after an operand".
  The program goes to `tests/` with `//~ ERROR LUS2011`.
- No row moves to another unit.

## The table of attributes (a1.10, a1.11, a1.12, defects 4 and 5)

As rustc holds its built-in attributes: one static table, each entry a
name, a template of its arguments and the places it stands
(`rustc_feature::builtin_attrs`, checked by `rustc_passes::check_attr`
against a `Target`). `attributes.rs` becomes:

- `Entry { name, arguments: Shape, place: Place }`, one row for each
  attribute of `syntax.md`, Attributes: `inline`, `noinline`, `cold`,
  `tagged`, `budget`, `role`, `instance`, `unfold_closed`, `polarity`,
  `property`, `reaches`, `log`.
- `Shape`: none; one name of a set (`tagged`: `u8` `u16` `u32` `u64`);
  one number above zero (`budget`); one name (`role`, `reaches`); names
  of a set (`property`); `name = value` entries, each value of a set
  (`polarity`); and the five of `log` (a name, a name, `front` or
  `back`, `unit = e`, `associative = e`).
- `Place`: what the statement must be. Two halves, each checked once,
  where what it reads is known:
  - by the form, before anything is elaborated: a definition, an
    `external`, a definition whose value under its marks is a `function`
    with a body, one whose value is a `type`;
  - by what is elaborated, where the definition already learns it: the
    function runs (not erased, theory.md, Three kinds of function), the
    `external` gives a sort, a former of class `tracked`, the `type`
    needs a tag (the check `definition.rs` already makes for `tagged`),
    the file is under the root `std`.
- One function reads a statement's attributes against the table into an
  `Attributes` value that holds what was read (the tag today); every
  reader takes that value, so no reader looks at the tokens again. Two
  attributes of one name, and `inline` beside `noinline`, are LUS1015.
  A name not in the table is LUS1014, its message listing the table.
- What each attribute means. `inline`, `noinline`, `cold` and `budget`
  are checked and change nothing (no backend; the budget's effect is
  1.17's unit). `polarity` is checked and accepted: a1.1 asks it to be
  read, and its meaning is unit 3's; since every declared former is
  taken positive today, accepting it admits nothing that is not already
  admitted (defect a1 1, unit 3). `role`, `instance`, `unfold_closed`,
  `property`, `reaches` and `log`, once their place and arguments are
  checked, are "the compiler does not read `#[role]` yet" (LUS9003,
  which unit 2 makes LUS9004): their meaning is the units of 1.1, 1.6,
  1.7, 1.2 and 1.10, and accepting them unread could accept what their
  meaning refuses.

## The parser (a1.1, a1.5, a1.6)

- **An attribute argument by name.** The arguments of an attribute are
  entries as a call's are, `arg ::= expr | name = expr`.
- **Hexadecimal numbers.** The lexer reads `0x`, then hexadecimal digits
  and `_`, with at least one digit, as one `Number` (a sign before it as
  for a decimal). One reader of a number's text, beside the lexer in
  `luminus_syntax`, gives its sign and its magnitude, decimal or
  hexadecimal (`natural::from_hex` in `luminus_structures`, O(digits));
  `literals.rs` and the reader of `budget(n)` go through it. Decimal
  numbers take no `_`, as `values.md` says.
- **The expected list is never empty.** `Unexpected` holds
  `Expectations`, a type made only by a `const fn` that refuses an empty
  list at compile time, so an empty one cannot be written. The comparison
  that chains, today `&[]`, expects "the end of the comparison". A test
  of `luminus_syntax` over every kind of error is then not needed: the
  type is the guard. One test reads `a < b < c` and its message.

## The run reaches through a file with a syntax error (a7.36)

`sources.rs` scans only a file with no syntax error for the paths it
writes. The scan becomes that of every statement that parsed whole (a
statement the parser recovered from is a node of kind `Error`, which
`reaches` skips), so the files they reach are read and their errors
reported. A file with a syntax error is still not elaborated.

## Tests

- `tests/syntax/`: the hex literal, attribute arguments by name, the
  message of a chain of comparisons.
- `tests/elaboration/` (or the folder its subject names): the four
  programs of attributes, `attribute_polarity.lus`, and `.break` after
  an operand (LUS2011).
- `tests/modules/syntax_reached/`: `main.lus` and `app/broken.lus`.

## Size

About 800 lines: the table and its checks in `attributes.rs` (~350), the
lexer and the reader of numbers (~120), the parser (~60), the scan of the
sources (~40), the tests. The elaborator changes in `attributes.rs`,
the lines of `definition.rs` that call it, one arm of `expression.rs`
and `literals.rs::read`, which keeps clear of unit 11.
