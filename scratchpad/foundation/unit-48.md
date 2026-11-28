# Unit 48: the rest of `Valid`

Branch `unit/48-rest-of-valid`, from `origin/main` at `876a9df0`.

## What stands today (measured on `876a9df0`)

`luminus check --root std=library` on the row programs:

- `rep_of_pack.lus` (#965) passes as it is: `rep.rs` reads a value of
  `Unaligned(T)` as `rep` of its `unpack` at `T`, and `layout(Unaligned(T))`
  is `.Unaligned(layout(T))` at an open `T`. It needs its program in
  `tests/memory/`, nothing more.
- `own_array` (a6.26) passes where the array is in hand: in a body that
  runs (`v: Valid(Array(u8, 4), to_bytes(cells)) = _`). The audit's probe
  writes the hole as the body of a function whose result is a proof, whose
  binders are held `ghost` (`theory.md`, Three kinds of function;
  `tests/memory/in_hand.lus`, `parameter_erased`): there the array may hold
  an empty cell, and LUS3005 is right. The test holds both.
- `tag_of_scope`, `tag_of_bytes` (a6.25): LUS3005, "not read": a tag is read
  from closed numbers only.
- `narrower` (a6.27): LUS3005, "not shown bounded": `Bounded` is proved only
  of a local in hand, by `held_bounded` inline in `valid.rs`, and of an
  address read from pieces by two lemmas the decider names.
- `prefixed` (a6.31): LUS3005, "the length": the bytes are either written
  out whole or one stretch `contents(numbers(values))`, never both.

The rows are written in body form in the tests where a value in hand is
what the row is about, for the reason above.

## The table this unit removes

`valid.rs` names eleven lemmas of `bytes.lus` by role and calls each at its
binders by place (`roles.rs`, the roles after `Valid`):
`length_of_bytes_is_size`, `to_bytes_reads_back`,
`read_cells_make_valid_array`, `numbers_read_as_integer`,
`numbers_at_read_as_integer`, `number_at_reads_as_byte`,
`pieces_of_retyped_address_are_same`, `retyped_smaller_address_keeps_bound`,
`retyped_address_is_bounded`, `held_bounded` and `bytes_of_valid_value`.
It also proves its goals with a prover of its own (`proved`), beside the
driver of goals.

What the compiler trusts through it today:

- **`held_bounded`, unchecked.** It is an `external` (`Bounded` of any value,
  no premise), true only of a value in hand. The comment says "the kernel
  checks that the value is one"; it does not: only `held` (`Known::Held`)
  has the kernel's check (`call.rs`, `held_in_hand`). The decider asks the
  elaborator's `in_hand` and the kernel admits `held_bounded` of anything.
  This is the one place the table lets the compiler use a fact unchecked,
  and it is a hole of soundness inside `bytes.lus` (any definition of that
  file may call it).
- **The binders by place.** Each lemma is applied by the position of its
  binders, which the role's text checks only up to its `_`: a lemma
  reordered is a compiler fault, not an error at the library.
- **No rule's check.** Each lemma is used as a rule would be (an equation
  read where a goal needs it), without what LUS2051 asks of a rule.

Every lemma of the table is proved in Luminus and stands but for the two
externals (`held_bounded`, and `layout_apart` under `to_bytes_reads_back`),
whose lemmas are in `model/` (`std/bytes.v`). The one declaration of
`bytes.lus` that fails today is `frozen_keeps_number` (LUS3002), outside
the table; it is fixed in this unit as a defect met.

What proves each once the table is gone:

| Today | After |
|---|---|
| `held_bounded` by role, unchecked | the same external, checked by the kernel as `held` is: a value in hand alone (`Known::Held` read of both members). Read by a decider of `Bounded` |
| `length_of_bytes_is_size`, `to_bytes_reads_back` | one rule of a goal of `bytes.lus`, `Gives(Valid(T, to_bytes(item)))`, proved in Luminus from the two; its conditions `whole`, `Filled(item)`, `Bounded(item)` asked by the driver |
| `read_cells_make_valid_array` | nothing: the value of an array is the list of its cells (`convert.rs`, `array_as_cells`), so the decider gives the list to the constructor of `Valid` as any value, and its fields are goals like any other |
| `numbers_read_as_integer`, `numbers_at_read_as_integer`, `number_at_reads_as_byte` | rules of computation the decided procedures read: `fixed_integer_bytes(from_numbers(sign, width, values))` is `numbers(values)` where `values` has the count of the width (the external `bytes_from_numbers`, stated as a rule); `take` and `drop` through `contents` (prelude) and through `numbers` (`bytes.lus`) |
| `pieces_of_retyped_address_are_same` | a rule with a condition: `piece(address_as(T, of), k)` is `piece(of, k)` for `k` below 8 (from `address_as_pieces`) |
| `retyped_smaller_address_keeps_bound`, `retyped_address_is_bounded` | decided arithmetic: `address(at = address_as(T, of))` is `address(of)` as a rule of computation, and an address in hand gives its bound as a hypothesis |
| `bytes_of_valid_value` | a rule with a condition: `to_bytes(from_bytes(valid))` is the bytes where `Pads` holds, read by decided equality where `Kept` asks `same` |
| the decider's `proved` | the driver: each field a part (`Goal::named_part`) |

`address_as` and `address_as_number` move from `bytes.lus` to
`memory.lus`: a rule is stated in the file of its head, and the head of
`address(at = address_as(T, of))` is `address` of `memory.lus`, which cannot
name `bytes.lus`. It sits beside `retype` and `address_retype_computes`,
its like. The roles of definitions the walk builds or reads by shape stay
(`Valid`, `Kept`, `to_bytes`, `number`, `piece`, `address_as`,
`from_numbers`, `numbers`, `whole`, `size_of`, `layout`, `Bounded`): they
are what a value is made of, not facts.

Counts (`sh model/rows.sh --count`, all): 379 externals and 49 rows owed
before. No external is added: each rule is a definition proved from an
external that has its row, or from definitions. The rows of `address_as`
and `address_as_number` move to the section of `memory.lus`. After: 379
and 49, unless a lemma met on the way fails and owes otherwise; the report
says.

## The mechanism

**One walk over the layout, every proof a part.** `valid.rs` keeps its one
walk (`value_here`): it reads the value off the bytes node by node of
`layout(T)` (`LayoutNode`, the one decoder): a scalar from the bytes at its
place, a record field by field, a type with a tag or a niche the record of
the constructor its number names, an array cell by cell. A layout nobody
has written is nodes of these kinds, at any depth. What it reads is a
value; it builds the constructor of `Valid` at that value and asks each
field of the driver as a part, under the hypotheses it states (below). So
it proves nothing itself and names no lemma.

**The bytes** are read as a sequence of positions: the contents written
out, then at most one stretch `contents(numbers(values))` that ends the list,
its count a fact (`language/proofs.md`, The length). A scalar's bytes may
lie in the written part, in the stretch, or across the two: an integer
there is `from_numbers(sign, width, L)` with `L` the numbers written out
before the stretch then `take(k, drop(j, values))`; a `Byte` of the stretch
`number_at(values, j)`. Where the rules of computation do not read a byte
past the stretch, the hole fails as today.

**A tag that is a number of the scope** (a6.25). The tag is read one byte
at a time from the lowest. A byte that is `number(n = t)` with `t` no
closed number takes the digit the facts fix: for each digit some
constructor's number has at this byte (those whose lower bytes matched),
the decider asks `t == d` of the driver quietly; the first proved is the
digit. Where none is proved, it fails naming the split of `t == d` for the
first such digit not decided on the path (`Split::Equality`, `cases.rs`):
the driver splits on its decision, and asks again in each branch. Past
the last digit, no constructor is named, and the driver's contradiction
stage refutes the branch by decided arithmetic (`t < 2` with `t != 0` and
`t != 1`). This is the proof `proofs.md` states, a `match` on `t == i` for
each `i`, built by the one stage of cases, not by the decider. The three
lemmas `tag_after`, `tag_past`, `tag_past_last` of `bytes.lus`, written for
a proof by hand, are not read by anyone and go.

**The bound** (a6.27). `Bounded` gets a decider (`deciders.rs`, `TABLE`): a
value in hand is `held_bounded` of it, which the kernel refuses of any
other; otherwise it asks the goal `Bounded` computes to, with the bound of
each value in hand the value reads (`held_bounded` of each local in hand
it mentions) as hypotheses, so `address(of) + size(T) < 2^64` follows from
the bound of `of` and `size(T) <= size(U)` by decided arithmetic, and an
address not in hand owes its two bounds as goals, as `proofs.md` says.

**`Kept`** asks `Valid` of the bytes as a part, so the rule of a goal
answers it too, and `same` is decided equality with the rule of
`bytes_of_valid_value`.

Time: the walk is O(the nodes of the layout read and the bytes written),
as now; each field a part of the driver, so the cost of a field is that of
its goal: an equation of a scalar a comparison and the rules matched on
its terms. A tag of `b` bytes of a scope asks at most the digits of the
constructors at each byte, and the split is the stage of cases', within
its budget.

## Questions of the coordinator

1. Above, The table this unit removes.
2. One walk over the layout. Each case of the rows is a case of a node of
   it: a tag byte is a scalar the `Tagged` node places, wherever its value
   comes from; the array a node `Array` whose cells are read as any value;
   the prefix a matter of where a scalar's bytes lie, not of the type.
   A layout nobody has written is a tree of these nodes, which the walk
   reads at any depth and nesting. What it cannot read is a byte no rule
   reads, and the hole names it.
3. A rule of `rep.rs`, which is right: `rep` follows the layout, which the
   kernel computes, and `layout(Unaligned(T))` is `.Unaligned(layout(T))`
   at every `T`; `rep` of a value of `Unaligned(T)` is `rep` of its
   `unpack`, and `unpack(pack(x))` is `x` by the library's rule. A lemma
   would be a second statement of what the rule of `rep` computes. It
   passes today; the unit adds its program.
4. Research:
   - Miri's validity check (`rustc_const_eval`, `validity.rs`) is one
     visitor over the layout of a type, a scalar checked against its valid
     range, an enum's discriminant read then its variant visited. Taken:
     one walk over the layout for every type, the tag read then the
     record. Differs: Miri reads concrete bytes; here a byte may be a term,
     and the walk gives a value with its proof, checked by the kernel.
   - CompCert's `decode_val` (Leroy and Blazy, *Formal verification of a C
     memory model*): a pointer is decoded only from its fragments in
     order, else `Vundef`. Taken: an address from its eight pieces in
     order; differs: `address_as` reads them at another type, which owes
     its bound.
   - Lean's `simp` with conditional lemmas and a discharger, Isabelle's
     conditional rewriting: the reading facts are rules the library tags,
     their conditions discharged by the decided procedures. That is what
     replaces the table; the trust does not grow, each rule a proof the
     kernel types.
   - DPLL(T), theory combination (Nelson and Oppen): a tag that is a number
     of the scope is split on the equation of each candidate, the
     arithmetic refuting what is left, as `cases.rs` does for any equation.
   - RustBelt's ownership of a cell as its bytes is where unit 47 started;
     nothing more taken here.
5. What refuses each new mistake:
   - `held_bounded` of a value not in hand: the kernel, by the check of
     `held` (`Known::Held`), and an operator of the oracle that gives it
     a value not in hand.
   - a wrong value read, a wrong tag, a field not proved: the kernel types
     the term as any term.
   - a lemma named by role again in `valid.rs`: a line of the structure
     test, the roles `valid.rs` may name, each with why (the formers and
     definitions it reads by shape), as `TOKEN_ROLES` does for `tokens/`.
   - a rule restated wrongly: LUS2051 at the library, and the programs that
     rest on it fail.

## State: not finished

Landed on `main`:

- `held_bounded` stands on a value in hand alone (`Known::Held`, beside
  `held`); the oracle's `ghost_stands` leaves out a binder such a call
  reads (main 341c8568).
- A call of a member with no body (a `ghost` external, `address_as(T,
  of)`) is no value in hand (`count.rs`, `in_hand_value`): before,
  `held` and `held_bounded` stood on it, so `Bounded` of an address read
  at another type held with no bound. Program: `tests/memory/in_hand.lus`,
  `made_erased` (main a2169935).
- A left side that names a definition holding no parameter, as `u8` in
  `take(T = u8, ..)`, matches where the value holds it opened
  (`rules_in_force.rs`, `Key::Any`; critical pairs unify it with
  anything). Program: `tests/computation/conditional.lus`, `taken`
  (main a2169935). Meetings with every pair over every program passed.

On this branch, commit `wip(valid)` and the merge after it, not passing:

- `valid.rs` rewritten: one walk over the layout gives the value, and
  each field of `Valid` is a part asked of the driver; `proved` and the
  hints are gone. Arrays are read anywhere in the layout, in a record too
  (the value is `cells_as_array` of the cells, a maker of `bytes.lus`,
  `long` given as `.Reflexivity`).
- `Valid(T, to_bytes(item))` at its own type is the rule of a goal
  `valid_bytes_of_value` of `bytes.lus`; the decider leaves it to the rule
  (`own_bytes`). `length_of_bytes_is_size`, `to_bytes_reads_back`,
  `read_cells_make_valid_array`, `bytes_of_valid_value`, the two
  `retyped_*` and `pieces_of_retyped_address_are_same` are no role;
  `tag_after`, `tag_past`, `tag_past_last` are gone.
- `Bounded` has a decider (`valid.rs`, `bounded`): in hand by
  `held_bounded`, else the goal it computes to, with `held_bounded` of
  each local in hand it reads as hypotheses; `address(at = address_as(T,
  of))` is `address(of)` by the rule `address_as_number_computes`, for
  which `address_as` and `address_as_number` moved to `memory.lus` (their
  rows of `model/README.md` moved with them; the counts stay 379 and 49).
- An integer read from written numbers states its word as a part, the
  equation of its bytes with `contents(fixed_integer_bytes(x))`, proved by
  the rule `numbers_are_integer_bytes`, a hypothesis of the fields.
- The stretch `contents(numbers(values))` is still read at an index by
  `numbers_at_read_as_integer` and `number_at_reads_as_byte`, named by
  role: two lemmas of the table remain.
- `conditional.rs`: a value the tree proposes whose type is not its
  binder's (a binder named twice in a left side) is no match, where it
  was a compiler fault. `Check::natural_of`, a closed `Natural` of the
  former.

What fails on the branch:

- `tests/memory/bytes.lus`, `narrower` and `narrower_written`: LUS9004 at
  `read(at = retype(U = u16, at = at))`: a part the decider asks answers
  a wait where the search for tokens keeps none. Not read further.
- `tests/constants/checker_memory_bytes.lus`: `Valid(u16, [number(low),
  number(high)])` asked by the search for tokens inside a function the
  checker runs fails, though the same hole written in a body passes.
- `tests/memory/valid.lus`, `other` (a pair read as a `u16`): passed
  before the merge of `main` at a2169935, which brought
  `roles::library_call` (reads through bindings) in place of the file's
  own finder; fails after.
- `tests/memory/address_bound.lus`, `erased`: marked LUS3001, now
  LUS3005 from the decider of `Bounded`, which `proofs.md` names for a
  bound not shown. The mark is likely what changes.
- `Kept` below part 1 over numbers no closed value gives: `same` needs the
  word hypotheses of the `Valid` read, which `kept_of` does not pass on.

Rows: a6.26 and `rep_of_pack` pass written in a body that runs (no
program in `tests/` yet); a6.27 (`narrower`) passes with the decider of
`Bounded`; a6.25 and a6.31 are not done. For the tag, `digit_of_scope`
asks `t == d` and names `Split::Equality`, but makes the candidate with
`natural_like(n, ..)`, which makes no number of a `u8`: it needs a
literal of the type of `t`.

What was learned that the documents do not say:

- Decided equality interns a value as it computes it (`equality.rs`,
  `computed`), so a rule with a condition is met only at a call that
  stands in the goal or a hypothesis: `contents(rep(x))` computes past
  `fixed_integer_bytes(x)`, and the rule on it is never read. A decider
  that needs the rule states the call in a hypothesis.
- Splits a decider names one inside another (the stretch split at
  `values`, then at its tail) are proved in every case, and writing the
  proof by cases then escapes (`Escape::OutOfScope`); with the outer
  `match` written by hand it stands. The cause is in `writer/proof.rs`,
  `ProofPart::Cases` nested, not found. Reading the stretch by cases, with
  no lemma, waits on it.
- A step's local given as the proof inside a value that unfolds to a
  `Sized` cast (`cells_as_array(.., long)`) was written back as the bare
  list (LUS2001); with `.Reflexivity` it stands. Not traced.
- A rule over `numbers(take(c, v))` does not join the definitions
  (LUS2051); stated with a condition it is the decided procedures' only.

Next: fix the four failing programs and `Kept`, land the rewrite; then
the tag (a literal of a fixed integer type), the prefix (a scalar across
written bytes and the stretch), the programs of the rows in
`tests/memory/`, and the stretch with no lemma once nested cases are
written.
