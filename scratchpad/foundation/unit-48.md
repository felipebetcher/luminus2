# Unit 48: the rest of `Valid`

Branch `unit/48-rest-of-valid-2`. Open: the rewrite of the decider, the
oracle's `Unheld` and rows a6.25, a6.26, a6.27 and `rep_of_pack` are on
`main`; row a6.31 is left, and so are the two lemma roles of the
stretch.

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
  or an equation writes that computes past to a value form with no
  refinement read (`equality.rs`, `written_calls`; `Check::rests_on`).
- **A tag of the scope** (a6.25): the digit is made by the rule of a
  number at the type of the byte's number (`number_of`, `Check::number`),
  and the proof of `t == d` is a hypothesis of the fields.
- **The oracle**: `Unheld` gives the value a call of `held` or
  `held_bounded` stands on as `arbitrary(T)`, a member with no body;
  `NotInHand` is reached.
- **The structure test** lists the roles `valid.rs` names
  (`VALID_ROLES`).
- Rows a6.25 (`tag_of_scope`, `tag_of_bytes`), a6.26 (`own_array`),
  a6.27 (`retyped`) and `rep_of_pack` stand, each with its programs in
  `tests/memory/`.

Counts (`sh model/rows.sh --count`): 379 externals and 49 rows owed,
before and after.

Mutants (`net=oracle`, every program): 764,161 before `Unheld`, 764,179
after; `Unheld` 18 of 18 refused, for `NotInHand`; every other operator
the same count.

## What is left

1. **a6.31, bytes written before the stretch.** An integer across the
   written bytes and the stretch is `from_numbers` of the numbers written
   then `take(k, drop(j, values))`, its word proved by the rule
   `numbers_are_integer_bytes`, as for the bytes written (tried: one
   change in `integer` and `value_here`). It fails for want of rules the
   library cannot state where they live: `take(k, contents(numbers(v)))`
   is `contents(numbers(take(k, v)))`, and `length(numbers(v))` is
   `length(v)`; `take`, `drop` and `length` are of the prelude, and a rule
   is stated in the file of its head, while `numbers` is of `bytes.lus`.
   What I would do: a `map` in the prelude with the rules of `take`,
   `drop` and `length` through it, `numbers` defined as a `map`, the rules
   matched where the definition is opened (`rules_in_force.rs`,
   `Key::Any`); then the integer of the stretch needs no lemma either, and
   `numbers_at_read_as_integer` goes.
2. **The two lemma roles** (`numbers_at_read_as_integer`,
   `number_at_reads_as_byte`): the stretch read at an index, by
   `map` as above, or by cases (question 3). Reading it by
   cases needs splits one inside another; the last session saw the
   writer escape (`Escape::OutOfScope`, `writer/proof.rs`) there. Nested
   inversions in a goal of equality write and stand (a `match` on a list,
   then on its tail), so the escape is in what the stretch reading puts
   in the cases: likely a hypothesis passed as `more` to a part (the word
   of an integer, a step's local) that a split generalizes over. Not
   reproduced yet: reproduce it with the stretch read by cases, fix it in
   the writer with a test of its own, then take the lemmas out.
3. **`Bounded` of a value whose layout holds no address**, at a variable
   of an array type (`Bounded(cells)`, `cells: ghost Array(u8, 4)`): it
   computes to `OnCells` over cells not known, which no computation
   closes. `proofs.md` asks the bound of each address the value holds, so
   it holds of none: a lemma of `bytes.lus` by induction, a rule of the
   goal under the condition that the layout holds no address.
4. **`Kept` below part 1 over numbers no closed value gives**: `same`
   needs the word hypotheses of the `Valid` read, which `kept_of` does not
   pass on.
5. **The bare list** (question of the coordinator): a step's local given
   as `long` to `cells_as_array` was written back as the bare list
   (LUS2001); `array` gives `.Reflexivity`. It is the route unit 41
   closed in quote (a648e758): a list seen as an array whose proof of
   length quote cannot write in its scope escapes now (LUS3002), where it
   was written as its list. So it is a refusal still; what is left is why
   the step's local is out of the scope a value of the proof is written
   in. Give `long` as the part again to trace it.

## What was learned

- The rewrite of the matching of rules with a condition on `main`
  (`da1e4b2c`) reads only the calls that are nodes, and a value is a node
  as it computes: a call that computes to a value form was never met.
  A call that computes so only under a refinement (a case of a split),
  read as written, gave the closure calls whose numbers it split on, and
  the cases of `tests/memory/cells.lus`, `stepped`, did not end.
- The LUS9004 the last session saw on `tests/memory/bytes.lus` is gone
  since unit 26c's part A (a request whose type waited is answered once
  it is known): the decider waits on nothing there now. The search and a
  body differed only by the type of the bytes.
