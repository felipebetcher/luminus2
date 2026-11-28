# Unit 48: the rest of `Valid`

Branch `unit/48-rest-of-valid-2`, from `origin/main` with
`unit/48-rest-of-valid` merged. Open: the rewrite of the decider lands
with this part; rows a6.25 and a6.31 are left, and so are the two lemma
roles of the stretch.

## What stands (this part)

- **The decider of `Valid`** (`valid.rs`): one walk over the layout reads
  the value, and each field of `Valid` is a part asked of the driver
  (`Goal::named_part`); its own prover and the hints are gone. Arrays are
  read anywhere in the layout, the value `cells_as_array` of the cells.
  `Valid(T, to_bytes(item))` at its own type is the rule of a goal
  `valid_bytes_of_value` of `bytes.lus`. The type of the bytes is read
  from the binder of `Valid` at `T` (`bytes_type`), not off the value, so
  the search for tokens and a body ask one hole one way.
- **`Bounded`** has a decider (`valid.rs`, `bounded`): a fact, a value in
  hand by `held_bounded`, else the goal it computes to with the bound of
  each local in hand it reads as hypotheses. A failure names the value
  and its type (`proofs.md`, The bound of an address).
- **Decided equality** meets a rule with a condition at a call the goal
  or an equation writes that computes past to a value form
  (`equality.rs`, `written_calls`), read where the goal is asked, not in
  a case of a split (`Within::in_case`).
- **The oracle**: `Unheld` gives the value a call of `held` or
  `held_bounded` stands on as `arbitrary(T)`, a member with no body;
  `NotInHand` is reached.
- **The structure test** lists the roles `valid.rs` names
  (`VALID_ROLES`).
- Rows a6.26 (`own_array`), a6.27 (`retyped`) and `rep_of_pack` stand,
  each with its program in `tests/memory/`.

Counts (`sh model/rows.sh --count`): 379 externals and 49 rows owed,
before and after.

Mutants (`net=oracle`, every program): 764,161 before `Unheld`, 764,179
after; `Unheld` 18 of 18 refused, for `NotInHand`; every other operator
the same count.

## What is left

1. **a6.25, a tag of the scope.** `digit_of_scope` asks `t == d` and names
   `Split::Equality`, but makes the digit with `natural_like`, a number of
   the `Natural` only. The digit is to be made as a literal is at the
   type of `t`: the rule of a number at its expected type
   (`literals.rs`, `number`), which gives a `Natural`, an integer of a
   closed sign and width, `convert` at an open one or a fraction, by the
   role of the type's former and no name. It needs a form of that rule
   from a magnitude and a type, with no node of the source.
2. **a6.31, bytes written before the stretch.** A scalar across the
   written bytes and the stretch: `from_numbers` of the numbers written
   then `take(k, values)`.
3. **The two lemma roles** (`numbers_at_read_as_integer`,
   `number_at_reads_as_byte`): the stretch read at an index. Reading it by
   cases needs splits one inside another; the last session saw the
   writer escape (`Escape::OutOfScope`, `writer/proof.rs`) there. Nested
   inversions in a goal of equality write and stand (a `match` on a list,
   then on its tail), so the escape is in what the stretch reading puts
   in the cases: likely a hypothesis passed as `more` to a part (the word
   of an integer, a step's local) that a split generalizes over. Not
   reproduced yet: reproduce it with the stretch read by cases, fix it in
   the writer with a test of its own, then take the lemmas out.
4. **`Bounded` of a value whose layout holds no address**, at a variable
   of an array type (`Bounded(cells)`, `cells: ghost Array(u8, 4)`): it
   computes to `OnCells` over cells not known, which no computation
   closes. `proofs.md` asks the bound of each address the value holds, so
   it holds of none: a lemma of `bytes.lus` by induction, a rule of the
   goal under the condition that the layout holds no address.
5. **`Kept` below part 1 over numbers no closed value gives**: `same`
   needs the word hypotheses of the `Valid` read, which `kept_of` does not
   pass on.
6. **The bare list** (question of the coordinator): a step's local given
   as `long` to `cells_as_array` was written back as the bare list
   (LUS2001); `array` gives `.Reflexivity`. Not traced yet: give it the
   part again and see whether unit 41's quote (LUS3002 where a list seen
   as an array cannot be written in the proof's scope) answers it.

## What was learned

- The rewrite of the matching of rules with a condition on `main`
  (`da1e4b2c`) reads only the calls that are nodes, and a value is a node
  as it computes: a call that computes to a value form was never met.
  Read as written everywhere, the triggers changed the cases of
  `tests/memory/cells.lus`, `stepped`; at the goal as asked they do not.
- The LUS9004 the last session saw on `tests/memory/bytes.lus` is gone
  since unit 26c's part A (a request whose type waited is answered once
  it is known): the decider waits on nothing there now. The search and a
  body differed only by the type of the bytes.
