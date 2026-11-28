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
- The end of a path whose hypotheses contradict (a5.17, the 16 lines
  of `waits.txt`): an end of a meeting where a token is at stake and the
  hypotheses contradict is reached by no value, its value a statement and
  its path ended by the refutation (`meetings.rs`, `reached`, `give`); a
  meeting none of whose ends is reached gives an erased `Empty` beside its
  value, so what follows it is read as contradicting in one lookup, by the
  search too (`tokens::find_among`); a request answered by the
  contradiction has its open arguments decided by it
  (`tokens::refuted_arguments`, `Settled::Refuted`). `language/tokens.md`,
  Where the hypotheses contradict. Program: `tests/tokens/contradiction.lus`.
- A request answered by the contradiction leaves it in scope: a
  statement of `Empty` in front of the statement in work
  (`tokens::refuted_in_front`), so what follows, at any depth, reads it in
  one lookup; and an end of a meeting reads whether its value ended the
  path once the value is walked (`meetings::met`, `ended_since`).
  Program: `tests/tokens/contradiction.lus`, `read_nowhere`.
- A `tracked` field given in a start is bound with no name as an erased
  one is, and the mend takes it as the piece of its field: a piece is
  named by its field (`Piece::field`), and `pieces::mend` derives the
  pieces of the new content in the kernel's order and asks its caller for
  each by the piece (`tokens/mend.rs`, `mended_at`). Program:
  `tests/memory/variant_starts.lus`, `key_given`.
- a5.17, a scrutinee that is no variable (a field of a local with no
  value, a field of what a call gives): a new variable stands for it in
  the cases, the address asked and each token, at its address and at the
  other side of each equation in scope it is a side of, read over it
  (`tokens/cases.rs`, `Scrutinee::read`, `sides`); the `match` written is
  on the scrutinee with the motive a program's `match` gets
  (`rows.rs`, `motive_read_off`, shared with the rows), each branch with
  its `Equal(e, .C(fields))`, along which the token is cast. Programs:
  `tests/tokens/match_address.lus`, `field_of_binder`, `field_of_call`.
- A proof by cases on a value that is no variable is the `match` on the
  value, its motive the function type of the hypotheses read over its
  variable, applied to them (`luminus_kernel`, `TakenOver`;
  `cases.rs`, `generalized`): the function of the variable called on the
  value reduced where a cast wrote the proof back, and the kernel refused
  it. Program: `tests/equality/cases_written_back.lus`.
- The `match` the checker writes on a `ghost` scrutinee runs nothing: a
  `match` whose value is out of the program, nothing keeps it or it is a
  token, runs where a branch runs, a value in the program used once or a
  new value (`replay/runs.rs`, `At::out_of_program`; `language/theory.md`,
  rule 5). Program: `tests/tokens/match_address.lus`, `ghost_scrutinee`.
  A branch runs where it uses a value in the program used once, calls an
  action that runs or holds what may not end; a move runs nothing
  (`tests/usage/ghost_match_runs.lus`). The oracle makes the `Ghost`
  mutant of each such scrutinee or checks it admitted, never neither
  (`mutants.rs`, `scrutinees`); `model/README.md` has the row of what such
  a `match` owes.
- A cell of an array started (a4.35): the write of a start to
  `p.dereference[i]` starts the cell at the element's address
  (`places::element_written`); what is at an address is read through the
  class of its root and the relation of two addresses
  (`tokens::at_address`, the one reader; `request::of_class`), so a path
  through another name `index` binds finds the shell; the array is mended
  from the cell mended from its shell (`sliced.rs`, `windows_mended`).
  Program: `tests/memory/variant_starts.lus`, `started_cell`.
- `fractional_of_shell` splits a shell of an access whatever its content
  holds (`Or` of the family of `Access` and `Splits` of the family's
  token). Program: `tests/tokens/shell_fractional.lus`.

## What is left

Two landings, in this order: item 2, then item 3, which closes the unit
(this file and the plan's entry 38 go in its commit).

**2. A proof by cases states the hypotheses the rule gives** (on the
branch `unit/38-a-variant-in-a-cell-10`, landing). What a branch of a
`match` binds after its fields is one answer, the rule's
(`matching.rs`, `bound_equations`), which the probe gives every writer
(`Probe::hypotheses`): the five makers of a case read it through
`cases::case_bound`, `proof.rs` binds it (`case_binders`), `cases_over`
binds the equation of the value where the probe of the value says the
rule binds it and `.Reflexivity` where it solves it, and quote keeps of
a `match` written over the variable of a motive as many hypotheses as
the probe of a variable gives (`bound_on_a_variable`). `DECIDERS` lists
each writer of `branch_with` and each asker of `bound_equations`.
Programs: `tests/equality/cases_taken_over.lus`,
`tests/matching/motive_under_refinement.lus`.

The causes, read with the kernel's own trace, differ from the first
reading:

- LUS2008 at `match pick(n)`: quote guessed by the head of the scrutinee
  whether it wrote the scrutinee as the variable of a motive, and missed
  a member with no body at its arguments (a rigid). Read over the case
  variable, the `match` in the type of `same` kept the equation the rule
  no longer gives on a variable. Nothing refines `pick(n)`: the program's
  branch binds `Equal(pick(n), .Red)`, which the search reads; it splits
  `n` first because its walk takes the variable arguments of a member
  with no body as scrutinees (`waited`), then takes `pick(n)` over. A
  direct proof needs decided equality to reduce a `match` whose
  scrutinee's class holds a constructor, which is not built.
- Under it, the kernel's count stood the callee of a call at `Callee`
  whatever its type, so the `match` a taken-over proof applies to its
  hypotheses counted as one that runs on a value out of the program
  (`NothingToLookAt`). The callee of a type held `ghost` stands where a
  value nothing keeps does now (`SubjectKind::Callee`, rule 5): what
  makes it runs where something in it runs.
- LUS7001 `FieldCount` in `refuted_left`: no writer of a proof. The
  meeting's result `Token(match option { .. })` is written where the
  meeting is decided and read, as the motive of `match n { }`, inside
  `.Right`, where `.Left` no longer fits and the rule asked the
  equations it began with. The rule was not stable under a refinement of
  the scrutinee. A branch for a constructor that does not fit now binds
  the equations it began with, or none where it states none.
- The oracle read a variable as having no value where a branch around
  refines it: `DropBranch` dropped a branch of a constructor that no
  longer fits, and `Capture` captured a variable refined to a
  constructor of no field, which the count reads as no value. Both were
  refused for `FieldCount` until now. Both skip a variable a branch
  around may refine (`Seen::refining`, `may_refine`); and the reading of
  a branch that runs counts a value in the program used once, as rule 5
  says (`scrutinees`).

**3. A token above the address in one case, or several pieces at it**
(LUS4008, LUS4020). `tokens.md` says a case is answered as in a branch,
where the search cuts and mends, so this is a case not built. The answer
to the coordinator's question: the `match` the checker writes for the
cases (`tokens/cases.rs`, `written_in_front`, `matched`) is not one more
caller of the writer of a branch's body. It drives the kernel's rule of
a `match` itself (`eliminate`, the steps of `SplitStep`), as the rows
do (`rows.rs`, `split_driven`, `Rows::branch`), and shares the motive
(`motive_read_off`), but each branch is an expression its closure
writes (`expression::checked` of a token, or `call::tupled`), with no
sequence of its own. A program's branch is a block walked by
`statements`, which opens a front (`front.rs`, `Front::Body`), so
`front::statement_began` finds the branch's statement and the moves of
the search stand in front of it under the branch's refinement. In the
checker's `match` no front opens: `statement_began` finds the outer
statement (`Front::Writing`), where the case's refinement is not in
force, so a cut or a join the case needs has nowhere to stand. The fix:
the branch body is a sequence the rule of a sequence writes (a body of
no statement and its value, through the driver `statements` uses), so
that a front opens in it and the search's answer by an address
(`address.rs`, `by_address`) runs there. It is no new mechanism: the
checker's branch becomes one more caller of the one writer of a
branch's body.

What the front does not settle, found in this session: after a move in
one case the cases hold different tokens, and the tuple the checker's
`match` gives must carry each case's out of the branch. With
`at = match side { .First { p.left.pointer } .Second { b } }` and `hp`
at `p`, `hb` at `b`, the case `.First` cuts `hp` and answers by the piece,
leaving the shell and the piece at `right`; the case `.Second` answers by
`hb` and leaves `hp` whole. Today a field's type differs between cases
only at its arguments (`one_value`). A program's `match` avoids this
because the read stands inside the branch and its meeting mends there
(`/tmp/u38/i2/by_hand.lus`, `by_hand` passes, `cased` is LUS4008). The
design taken: what a case leaves of a token the search took in some case
is a field whose type is the `match` of the scrutinee over each case's
(the token whole, or the tuple of what the moves left, `Unit` where
nothing), and a token whose type is such a `match` is read by a later
request under each case, where the mend stands in that branch. This is a
conditional resource, as Viper's `b ==> acc(x.f)` and Iris's
`if b then P else Q`; `tokens.md` says it in a sentence.

- The model, the niche read through an access: `le_num_bytes_of`
  (`wide.v`) fixes the bytes of the number a load reads at every width;
  the reading of the niche's cells out of the access is owed
  (`model/README.md`).

## Learned

- A declared function whose result names a field by an equation read the
  sides of each later equation at their weak heads, and a side that is a
  field left to the call computed the call again (LUS9002, the stack):
  fixed in the kernel (`equation.rs`, `named_value`, given the call), with
  `tests/constants/field_left_to_call.lus`.
- A `match` of the program on a field path inside a type, as the result
  of a function type a block binds, opened the record in front of the
  statement where the type's binder is not in scope (LUS9003): fixed in
  `front::opened_local`, which asks `erased_statement_here`.

- A tuple whose type no binding states, in a branch, is walked late
  under a closed front, so a read in it that needs a cut fails: the cause
  and what its fix needs are in `README.md`, Open.
- A `match` on a local with a cell whose value is known left the part of
  the end no value reaches placed nowhere (fixed, `meetings::give`).
- The audit program `a4/m2/variants.lus` writes positional patterns
  `.Taken(_, _)`, refused by LUS2059 where the callee runs, a `match` on
  an address with no token, and `.Empty { p.guest.pointer }`, a field
  `.Empty` has not; the programs in `tests/` are written right.
