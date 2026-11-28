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

On the branch (commit `9ae3ba320` and after):

- Parts 1 and 2: the field step names its constructor (`FieldAt`); the
  cut and the mend at `.C`; LUS3002 for a mend to another constructor;
  `Primitive::Tag` and `Given::looked`; a `match` on an address
  (`luminus_elaborator`, `tags.rs`), through the access or a shell, LUS4018
  at the niche shape. A catch-all of a `match` on an address names the
  address (`language/syntax.md`, a sentence added). Programs:
  `tests/memory/variant_cells.lus`, `tests/memory/full_variant.lus`,
  `tests/matching/match_address.lus`.
- Part 3 for a cell: the start (`starts.rs`, the kernel's cut reading
  `kept` off the shell it states, the mend reading the constructor from
  `kept`), `.Uninitialized` at part 1 where every piece is empty.
  Program: `tests/memory/variant_starts.lus`.

## What is left

- The fix of LUS4018 at the niche shape: an edit that adds `#[tag(u8)]`
  before the statement of the type. The place of another statement is
  not at hand where the error is found (`Place` is a statement and a
  token in it); the type may be in another file, where no fix is.
- A local started by a binding with `.Uninitialized` entries
  (`m: Message = .Page(bytes = .Uninitialized);`): the binder needs a
  cell, which `places.rs`, `has_cell`, does not give it (a change to
  `memory.md`, A local with an address, which lists what gives a cell).
- A cell of an array started (needs unit 34's cut by cell).
- `.Uninitialized` below the fields of `.D`, and an erased or `tracked`
  field given in a start.
- a5.17 (part 5), the shell of another former (part 6), unit 37's index
  equation and unit 14's erased path (part 7).

## Learned

- A tuple whose type no binding states, in a branch, is walked late under
  a closed front, so a read in it that needs a cut fails (README, Open).
- The audit program `a4/m2/variants.lus` writes positional patterns
  `.Taken(_, _)`, refused by LUS2059 where the callee runs, a `match` on
  an address with no token, and `.Empty { p.guest.pointer }`, a field
  `.Empty` has not; the programs in `tests/` are written right.

## Next

Part 6, as designed and not built:

- `memory.lus`: `Shell` gains a last binder `family: function (T: Type,
  at: Pointer(T), content: Content(T), part: Part) -> tracked Type =
  function (T, at, content, part) { Access(at, content, part = part) }`
  (`Access` is declared before `Shell`); `no_mask_of_shell` and
  `fractional_of_shell` take it. A trait `Shelled(Token)` of that family's
  type, a `ghost type` of no field as `Divisible`, `#[role(Shelled)]`,
  `Known::Shelled` (`known.rs`, as `is_divisible`), and its row in
  `model/README.md`: an instance assumes its former is cut so, owed.
- Kernel: `shell_parts` reads seven (`known.rs` checks the arity, 6 today);
  the cut through an instance reads the instance's former, `Divisible` or
  `Shelled`; through `Shelled` it is `cut_stands` with the token's
  `[of, at, content, part]` read at the family's places (as
  `divided_whole` reads them) and each piece the family at its field in
  place of `Access`, the shell naming the family. The mend takes the shell
  alone, as an access's: its family says which token it gives, and a
  shell exists only from a cut that took the instance.
- Elaborator: `pieces.rs`, `shell_type` writes the family; the search
  cuts a token whose former has a `Shelled` instance as it cuts an access
  (`tokens/address.rs`, `cut_down`, where `is_access` chooses today).
- Program: `a5/m2/shell_other_former.lus`, its instance written
  `#[instance] external shelled_of_mine: Shelled(function (T, at,
  content, part) { Mine(at, content, part = part) });`.
