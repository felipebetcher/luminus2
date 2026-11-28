# Unit 38: a variant in a cell

The unit is open. This file is its plan while it runs, and the hand-over
if a session stops before the rows close.

## Rows

| Row | Program | Part |
|---|---|---|
| a4.32, a4.33 | `a4/m2/variants.lus` `guest_of`, `guest_address`, `nowhere` | 1, 2 |
| a4.34 | `variants.lus` `written` | 1, 3 |
| a4.26, a4.35 | `variants.lus` `started`, `half_full`, `local_started`, `record_started` | 3 |
| a4.36 | `variants.lus` `tag_through_shell`, and a niche type (LUS4018 with its fix) | 2 |
| a2.11 | `a2/p2/match_address.lus` | 2 |
| a5.17 | `a5/m2/match_address.lus` | 5 |
| a4.2, a4.4 (`whole_coin`) | `a4/m2/full_variant.lus` | 4 |
| unit 33 | `a5/m2/shell_other_former.lus` | 6 |
| unit 37 | the index equation the mend owes | 7 |
| unit 14 | an erased field of a record in a cell read as a projection of the content | 7 |

## Design

**1. The step of a field names its constructor.** A variant in a cell is
the record of `.C` (`memory.md`, A variant in a cell), so a field of it is
a field of `.C`: the field step is `Field { constructor, field }`, in the
kernel (`AddressStep::Field`, `Elimination::Address`,
`Primitive::FieldAddress`) and in the search (`addresses::Step::Field`).
A record is the case of one constructor. The frame of a cell type is read
at a constructor (`Check::frame` at a number, beside the one a value is
at), so the address of a field, the cut and the mend read the fields of
`.C` with no new rule. Relation: same constructor and field, `Same`; same
constructor, another field, `Apart`; two constructors, `Doubt` (no law
relates their addresses, `memory.md`). This is rustc's
`Downcast` then `Field` fused: a downcast alone names no cell and no
token, so it is no step of its own here. The elaborator chooses the
constructor of `p.f`: the one the token at `p` states, else the innermost
branch of a `match` on `p` around it, else LUS2011.

**The cut and the mend at `.C`.** The cut of an access whose content is
`.Initialized(.C(...))` is the record cut of `.C`; the shell's content
keeps `.C`, and so the tag. The mend gives `.C` and no other (LUS3002),
or `.Uninitialized` at part 1 where every field is: the mend reads the
constructor off the shell (its content, or `kept`).

**2. A `match` on an address.** The scrutinee is the content `v` read
through a token at `p`, a new primitive `Primitive::Tag`: its parts are
the token (an access at any part, or a shell where the layout has the
tag shape or no tag) and `v`; its value is `v`, so each branch refines
`v` and the token's type with it. The count holds the token as looked at:
it must not be taken, and it is not taken (a new way a part is held,
`Given`). Rule 5 reads the tag in the cell, so a `match` on it is no
`match` on a value out of the program. The kernel checks that the
token's content is `.Initialized(v)` and, for a shell, the shape of the
layout; it trusts that the bytes of the tag at `p` say the constructor of
the content, which the model owes for `Access` already, and for a shell
that the cut leaves the tag bytes in it (`model/README.md`, a row).

**3. The start.** `mutable p.dereference = .D(f = .Uninitialized, ...)`
writes the tag (no store at the niche shape or for a record) and leaves
the cell cut at `.D`: a shell with `kept = .Some(n)` and content
`.Uninitialized`, and an empty access per field; the fields given are
written. No new rule: it is the cut of an empty access (which exists),
at the constructor its shell keeps, `kept = .Some(n)`; the code of such
a cut is the store of the tag. The mend from a shell with `kept` gives
`.D` of what the cells hold, or `.Uninitialized` where all are empty
(LUS4005 for an empty cell beside a full one). A local and a cell of an
array are started the same way.

**4. Full of a variant and a linear type; a variant moved out whole.**

**5. A request whose address is a `match`** (`tokens.md`), answered
under each constructor of the scrutinee.

**6. The shell of another former.** `Shell` gains a last argument, the
family it was cut from, `function (T, at, content, part) -> tracked
Type`, whose default is the family of `Access`. A former whose token
holds its content is cut and mended with a shell through its instance of
a new trait of `memory.lus`, `Shelled(Token)`, an `external` instance as
`Divisible`'s is. One shell for every family.

**7.** The index equation of the mend (unit 37); the erased path (unit 14).

## What is trusted, asked by the coordinator

- `Primitive::Tag`. Nothing that exists serves: the scrutinee must be
  the content `v` itself, so each branch refines it, and the tag is no
  field with a value the program holds. It checks that the token's type
  is `Access(T, p, .Initialized(v), part)`, or `Shell(T, p,
  .Initialized(v), ...)` where `layout(T)` has the tag shape or no tag.
  It trusts that the load of the tag at `p` gives the number of the
  constructor of `v`: proved, `shell_reads_tag` with `variant_shell_tag`
  (`model/theories/variant_cells.v`), already a row of The forms the
  checker has built in; through an access, `access_tagged_owned` reads
  the same bytes.
- "Looked at" in `Given`: a rule of the count, which both runs replay,
  so nothing is trusted. A read takes the access and gives it back as a
  new value; the tag read cannot, since the primitive's value is `v`.
- The start: no new rule, the cut of an empty access at the constructor
  its shell keeps. Trusted: the store of the tag the cut emits makes the
  shell `kept = .Some(n)` states. Owed by the model (no lemma names
  `kept`, `model/README.md`): a row is added there and in `language/README.md`.
- `Shelled(Token)`: the trait has no field, since what its cut gives is a
  tuple the fields of each record decide, as `Divisible`'s; so its
  instance is an `external` wherever it is written, and the library adds
  none (the cut of an `Access` is built in). A program's own `Mine` is an
  `external` former: what it means is the program's assumption, and its
  instance is one more. It could be proved only of a former that is a
  definition, a record over an `Access`, and that one needs no instance:
  its access is opened and cut as any.

## What stands

On `main` (`8143d464c`) and on the branch `unit/38-a-variant-in-a-cell-2`:

- Parts 1 and 2: the field step names its constructor (`FieldAt`); the
  cut and the mend at `.C`; LUS3002 for a mend to another constructor;
  `Primitive::Tag` and `Given::looked`; a `match` on an address
  (`luminus_elaborator`, `tags.rs`), through the access or a shell.
  LUS4018 at the niche shape writes `#[tag(W)]` in front of the statement
  of the type where it is a type of the file of the error; where it is
  of another module the message names it and there is no edit (the
  kernel's `TagBytes` says where a layout keeps its tag). Programs:
  `tests/memory/variant_cells.lus`, `tests/memory/niche_elsewhere/`,
  `tests/memory/full_variant.lus`, `tests/matching/match_address.lus`.
- Part 6: `Shell` names the family it was cut from, the access's by
  default; `Shelled(Token)` of `memory.lus` is the trait of a cut with a
  shell, whose instance the kernel's cut takes (`divided.rs`, `Family`;
  `cells.rs`, `cut_stands`, `mend_stands`) and the search finds
  (`tokens/divided.rs`, `cut_shelled`; `tokens/mend.rs`, `mended_at` by
  the former asked). `no_mask_of_shell` and `fractional_of_shell` take the
  judgment of the family's token as a premise. Program:
  `tests/tokens/shell_other_former.lus`.
- Part 3: the start of a constructor in a cell (`starts.rs`); a start at
  any depth, each field written a start started in its own cell; a local
  bound to a start has a cell made empty and started (`memory.md`, A
  local with an address); an erased field given in a start is bound with
  no name and taken by the mend of the shell (`Logs::started`). Program:
  `tests/memory/variant_starts.lus`.
- Part 7, the erased path: a field with no cell is read through its
  address where nothing runs, a projection of the content
  (`places.rs`, `cells::content_field`). Program:
  `tests/memory/erased_field_path.lus`.
- a5.17: a request whose address waits on a `match` is answered under
  each case (`tokens/cases.rs`, called from `tokens/address.rs` where no
  candidate answers): the scrutinee found on the address, a candidate's
  address or the side of an equation in scope; each constructor probed;
  the tokens the cases chose taken apart in front by a `match` the
  checker writes, an argument that differs between cases written as a
  `match` on the scrutinee. Programs: `tests/tokens/match_address.lus`,
  `tests/tokens/match_address_missing.lus`.
- The model: `variant_start` proves the start at the tag shape
  (`model/theories/variant_cells.v`).
- Part 7, the index equation: the mend's record meets the cell's type
  through `expression::checked`, cast along a fact in scope, LUS2001
  otherwise (`tokens/mend.rs`). Under it: quote writes the family of an
  `ap` bound with its type (`writer/quote.rs`, `family`), and a field of
  a cast that waits is the field cast (`cast.rs`, `cast_projected`;
  `theory.md`, Indexed types). Program: `tests/memory/index_record.lus`.
- The search under hypotheses that contradict (`tokens.md`, Where the
  hypotheses contradict): an address proved the same by decided equality
  alone is answered by the contradiction at that token's type, and no
  token is taken (`tokens/address.rs`); a refutation is a `match` with no
  branch written by the rule, so the count reads that the path ends
  (`statements.rs`, `refuted_body`).
- `fractional_of_shell` splits a shell of an access whatever its content
  holds (`Or` of the family of `Access` and `Splits` of the family's
  token). Program: `tests/tokens/shell_fractional.lus`.

## What is left

- The end of a `match` where the hypotheses contradict (the 16 lines of
  `waits.txt`, LUS4023): the rule says it is reached by no value. Built
  and taken out: `met` asked `contradicts` where a token is at stake and
  gave such an end the refutation whether tokens cross or not. With it
  `tokens/match_address.lus` passes every pair, but the whole meetings
  fail 24 checks (`memory/locals.lus`, `tokens/meetings.lus`,
  `tokens/under_an_or_pattern.lus`, the same eight pairs): where the scope
  around a whole `match` contradicts, every end is reached by no value,
  nothing fixes what crosses, and a read after the `match` meets an open
  part (LUS9003). An end is refuted only where the contradiction is its
  own, not the scope's around the meeting: what the meeting's start
  already contradicts stays as the ends before (the first end fixes what
  crosses). Asking `contradicts` at an end inside a loop goes through
  `heads::where_it_stands`. The end of a body whose parameters
  contradict is the same rule, and with no rewrite: this is LUS4001,
  the token the read gave back left on the path, and goes in
  `tests/tokens/contradiction.lus` once it passes:
  ```lus
  (Pointer, Access) = std.memory;
  Side = free type { First, Second };
  written = function (side: Side, a: Pointer(u64), b: Pointer(u64), x: ghost u64, y: ghost u64,
                      ha: Access(a, x), hb: Access(b, y), one: ghost Equal(side, Side.First), two: ghost Equal(side, Side.Second))
      -> (value: u64, ha: Access(a, x), hb: Access(b, y)) {
      at = match side { .First { a } .Second { b } };
      value = at.dereference;
      (value = value, ha = _, hb = _)
  };
  ```

- `.Uninitialized` in a `tracked` field given in a start: its token would
  be a piece the mend takes, which the mend does not ask yet.
- A cell of an array started (a4.35): unit 34's cut by cell is on `main`
  (`tokens/sliced.rs`, `Sliceable` with `as_cell` and `as_array`). Tried
  and set aside, three steps, the first two working:
  `mutable p.dereference[0] = .Taken(guest = 1, since = .Uninitialized)`
  goes from `places::element_written` to `write_cell` at the address
  `element_address` gives where `starts::is_start` holds; `whole_empty`
  then needs the part of the access above the cell, and
  `tokens::access_part_at` reads only the root of the address, which for
  the name `index` binds in front is a projection with no local root:
  read the root through its equation too (`addresses::read`), as the
  search does. The start then passes. The third is open: a later path
  `p.dereference[0].since` is written through another name `index`
  binds, and `stated_constructor` finds no shell, since the shell is
  kept under the root of the first name. The index of tokens by root
  (`unify::tokens_at`) has to read such an address on through its
  equation, or `stated_constructor` compare by `addresses::relation`
  over the tokens of the read root. Program:
  ```lus
  Seat = type { Free, Taken(guest: u64, since: u64) };
  started = function (p: Pointer(Array(Seat, 2)), held: Access(p, [Content(Seat).Uninitialized; 2])) -> (held: Access(p, _)) {
      mutable p.dereference[0] = .Taken(guest = 1, since = .Uninitialized);
      mutable p.dereference[0].since = 2;
      (held = _)
  };
  ```
- a5.17, a scrutinee that is no variable: the rule binds it with no name
  first, which is not built; `side: Side` given by a call, the `match`
  waiting on a projection of the result, is still LUS4008. It needs the
  value bound in front as a variable with its equation, as `cases.rs`,
  `generalized`, does, and the tokens cast along it.
- a5.17, a token above the address in one case (a cut inside the branch)
  and several pieces at it (a join inside the branch): left to the
  search as before, and LUS4020.
- The `match` the checker writes for a5.17 runs, so a scrutinee whose
  type is not in the program is LUS4003. A `match` that only moves
  tokens could be erased: a question for the count.
- The model, the niche read through an access: `le_num_bytes_of`
  (`wide.v`) fixes the bytes of the number a load reads at every width;
  the reading of the niche's cells out of the access is owed
  (`model/README.md`).

## Learned

- A tuple whose type no binding states, in a branch, is walked late
  under a closed front, so a read in it that needs a cut fails: the cause
  and what its fix needs are in `README.md`, Open.
- A `match` on a local with a cell whose value is known left the part of
  the end no value reaches placed nowhere (fixed, `meetings::give`).
- The audit program `a4/m2/variants.lus` writes positional patterns
  `.Taken(_, _)`, refused by LUS2059 where the callee runs, a `match` on
  an address with no token, and `.Empty { p.guest.pointer }`, a field
  `.Empty` has not; the programs in `tests/` are written right.
