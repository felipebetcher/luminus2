# Unit 41: loops carry types

Branch `unit/41-loops-carry-types`. Rows: a3.18 (`tests/loops/token_invariant.lus`),
a3.24 to a3.27 (`tests/loops/tally.lus`), a2.13 (`tests/loops/exit_opens.lus`),
a3.29 (`scratchpad/foundation/audit/a3/p2/fill.lus`, entries now in the order
of the declaration). With them: the blame of a call that does not fit
(`tests/loops/telescope.lus`, unit 22), a binding that shadows a written
variable passed at a call (unit 12), a `match` with `break`s inside an
expression (unit 62), the 24g items (a token given back in a label's entry, a
token in a field of a carried local), a call that comes back in a `tracked`
function, and `loops.rs` split into writes, labels and loops (`s3 f9`; unit
65 has landed, so it may go now).

## State

- [x] **A, the entry finds the invariants** (`main` 323c2049b): a3.18.
- [ ] **B, the head as a meeting**: on the branch, not landed. `tally`,
  `exit_opens`, `net=programs` (452), the structure test and the nine
  programs that failed under `through-loop` with every pair pass (below,
  first item); the whole `net=meetings pairs=all` is the check left
  before `./land.sh`. What
  exists is in `compiler/architecture.md` (Where paths meet, the head of a
  loop), the elaborator's `CLAUDE.md` (`heads`), and the tops of
  `heads.rs` and `loops.rs`.
- [x] **Unit 22's item**: a call of a loop that does not fit is blamed at
  the call (`loops.rs`, `Jump::call`; `tests/loops/telescope.lus`).
- [ ] **fill** (a3.29): one cause fixed and set aside, one open (below).
- [x] **Unit 12's item**: a binding that hides a written variable is
  passed over at a call (`loops.rs`, `hiding`, `current_local`;
  `tests/loops/hidden.lus`).
- [ ] **C**: unit 62 and 24g items, the call that comes back in a
  `tracked` function, the split of `loops.rs`. Not begun.
- [ ] **The address, the part and the type arguments** of a carried token
  as parts (below).

## What is left, in order

0. **B's meetings under `through-loop`.** Every program is put inside a
   loop by that rewrite, so every token it uses is carried with parts.
   A step that reads a part where it stands reads through one door,
   `heads::where_it_stands`: it runs any reading, takes from the kernel's
   one record of what a reading met (`Check::rested_on`, `Region::met`)
   the unknowns its answer rests on, keeps each part of a head that waits
   they reach through the comparisons that wait (`rested_parts`), wakes
   what waits on the way, and reads again. The readers that take a value
   apart go through it and are each listed in `DECIDERS`: a content
   (`heads::content_value`), a cut (`heads::cut_pieces`,
   `heads::divided_pieces`), the constructor indices leave
   (`statements::alone`); and the search compares and matches through it
   (`request.rs`, `same_argument`, `matching`), as a cast does
   (`casts.rs`, `cast_where_equal`). A part is solved by no solution that
   makes an unknown beside it (`Restricts::Nothing`): that pair waits.
   A binder the walk solves to a part applied is written again from its
   value once the part is decided (`heads::solved_to_part`,
   `Check::solution_written_again`), as Lean's `instantiateMVars`
   beta-reduces an assigned metavariable at a head: the frozen term held
   the function the part was solved as, which the kernel judged a lambda
   that captures (`concurrency/orders`). The opened binder is no
   hypothesis (`unify.rs`, `enter_scope`): the stage of hypotheses found
   a binder left out among its fields (`concurrency/sequential_region`).
   The nine pass with every pair. The whole `net=meetings pairs=all`
   then failed on one program and the table:
   - `tokens/fractional` (`generic_halves`, `generic_joined`, LUS7001
     `CaptureOfFactNotObjective`, under `through-loop` and each pair
     with it). The same class as `orders`, which `solved_to_part` does not
     reach: a part applied, `?p(o)`, is written straight into terms
     during the walk (the arguments of an instance's call, the family
     of `Fractional` the checker writes), not through a binder solved to
     it, so the frozen term holds `(ghost function (o) { content })(o)`,
     and `Capturable(Content(T))` fails for a type variable `T`. The fix
     to build, in place of `solved_to_part`: quote writes a part applied
     through a stand-in, a new unknown of the scope it writes in, solved
     to the application, for an unknown the elaborator marks so (an
     entry's flag, set for each part when its head is made), and records
     each; once the head is decided, each stand-in's solution is written
     again from its value (`Check::solution_written_again`), which holds
     no function. Where the application's term reads a binder the quote
     opened itself, as inside a part's own solution, no stand-in is made:
     that solution stands only in the binders' types, which capture
     nothing (`count.rs`, a lambda in a type). The general form, a beta
     step in the freeze (`luminus_terms`, `block.rs`, `children` at an
     application whose head is an unknown solved to a function), needs a
     substitution the freezer does not have: it only raises.
   - The table of meetings: two pairs gained a statement (`another-module`
     and `loop` each with one feature, `r` to `p`). Run the test with
     `write-table` once the rest passes.
1. **fill.** Two changes are written and set aside, not committed: in
   `call.rs`, `left_out`, a token found last is checked as a `_` written
   there is (`expression::checked`, which casts along a fact), so
   `cells()` passes where `cells(access = _)` did; and in the prelude,
   `contents_of_replicate_hold_item`, a rule of computation
   `contents(replicate(n, v))` to `replicate(n, .Initialized(v))`, proved
   by induction on `n` with `prepend_same` (a lambda that captures `item`
   is refused by the kernel, LUS7001). `net=programs` passed with both.
   The step is a lemma, not an `external`: no row of `model/README.md`.
   The two, as written (the lemma after `contents_keep_length`):
   ```lus
   public contents_of_replicate_hold_item = function (T: Type = _, count: Natural = _, item: T)
       -> Computes(contents(replicate(count, item)), replicate(count, Content.Initialized(item))) {
       match count {
           .Zero { .Reflexivity }
           .Successor(_) { prepend_same(self(item)) }
       }
   };
   ```
   ```rust
   if let Some(found) = crate::tokens::answered_last(check, call, parameter, name.clone())? {
       let checked = crate::expression::checked(check, call, found, parameter.expected)?;
       return Ok(Answer::Given(checked));
   }
   ```
   What is still open is the cast at the exit. The token is
   `Access(buffer, .Initialized(append(...)))`, the result asks
   `Access(buffer, .Initialized(contents(replicate(n, value))))`, and `full`
   says `append(...) == replicate(n, .Initialized(value))`. `casts.rs`,
   `differing`, proves the pair `.Initialized(X)` against
   `.Initialized(Y)` whole, since it is no type, by decided equality, and
   decided equality fails under the constructor ("differ at argument 2")
   where it proves `X == Y` at the list type. The two sides stand at
   `Array(u64, n)` and `List(Content(u64))`, which convert only by
   `array_as_cells`. Look first at how `equality.rs` reads a constructor's
   field at a type that converts so. The program to run:
   ```lus
   (Pointer, Access) = std.memory;
   f = function (n: Natural, buffer: Pointer(Array(u64, n)), value: u64, k: Natural, fits: k <= n,
       access: Access(buffer, append(replicate(k, Content.Initialized(value)), replicate(truncated_difference(n, k), .Uninitialized))),
       full: append(replicate(k, Content.Initialized(value)), replicate(truncated_difference(n, k), .Uninitialized)) == replicate(n, .Initialized(value)))
       -> (access: Access(buffer, [value; n])) { (access) };
   ```
3. **The address, the part and the type arguments.** `syntax.md` says only
   the former is never opened; on the branch the address, the part and the
   type arguments of a carried token are no parts (`loops.rs`, `parted`,
   `tokens::choosing`). The text is right, and the design is to follow it:
   decision 1.10 says the access is no exception, and `meetings.rs` already
   opens a differing address at a `match` (a branch that allocates), so
   the loop's head is the one place the rule is two. Where the design
   parts from the text: an address or a part whose value at the entry is a
   written variable's but which the entry wrote over another local (the
   text keeps it first, then follows the variable; the branch refuses the
   call), and one no step of the body searches for that a call changes
   (the text opens it; the branch refuses the call). A body that searches
   for the token reads its address and part where it stands, so by the
   kept rule they are kept under either. To build: make them parts as the
   rest, and read through `heads::where_it_stands` what the search reads of a candidate
   before it indexes it by the root of its address (`tokens/index.rs`,
   `addresses.rs`, which unit 34 is changing; merge with it first).
4. **Unit 62.** `expression.rs`, `checked`, takes up what a part waits on
   before the part meets its type (`unify::part_ends`); without it 12
   programs fail under the plain order of wakes. Try it without, now that
   a call of a loop waits on its head (`Step::Turn`), and see which fail.
5. **24g** (`scratchpad/foundation/audit/owed.md`, 24g): a token given back
   in the entry of a label does not reach the label's body (`label`,
   `handed_to_label`); a token in a field of a carried local, spent by a
   use of the field, is passed whole (`carried_operand`). A program for
   each first.
6. **A call that comes back in a `tracked` function** (`values.md`, `loop`,
   Where nothing runs): `comes_back` asks `Standing::Erased`, which a
   tracked function's body is not. What says the kind of the function in
   work is to be found; a program in `tests/loops/comes_back.lus`.
7. **The split of `loops.rs`** into writes, labels and loops (`s3 f9`).
8. Then `net=programs`, `net=meetings pairs=all` (about 20 minutes under
   load, with `nice -n 10`), the structure test, and `./land.sh`; this file
   and the entry of `plan.md` go in that commit, what stays true placed
   next to the code.

## Learned

- An invariant's type cannot be copied from the entry over the binders: a
  hole in it (`length(...) == n`, proved at `i = 0`) is a proof for the
  entry's values. So the entry's tuple holds the written variables as erased
  fields, and the invariants are walked over them.
- A join point's function is typed under its own name (`join.rs`), so the
  body's binders stand one level past the signature's. So a part is an
  unknown made outside the join statement, a function of the binders it
  reads, as Agda's metavariables are.
- The opened binder's type is known before the body, a field for every
  part: an unknown in a binder's type makes `solve_to_spine` wait.
- The decision takes up what it wakes itself: a net held a wake to the end
  of its statement, and the calls missed the join point's measure.
- A step that takes a value apart where it stands (a read of a cell, the
  constructor a type's indices leave, a cut, a path to a field) cannot wait
  for the head: the rest of its block is read under it. It reads through
  `heads::where_it_stands`. Anything that answers "none" where an index
  is unknown is such a step, and gave a wrong answer quietly before: the
  merge with `main` brought two more (`sliced.rs`, `viewed.rs`), which
  the structure test refused. The record of what a reading met is too
  broad for a check after the fact: unification and meetings meet the
  parts without resting on them (46 times in `tally`).
- A defect a test of the branch showed only under a meeting's rewrite
  (`tokens/candidates_indexed` through a loop): run `net=meetings` on
  `tokens/` after a change to the head.

## Answers to the coordinator

**The order of weakening.** The rounds are simultaneous: each checks every
part under one assignment and moves every part that fails to its next
candidate at once. No order of the parts or of the calls is read; the
order of a part's candidates is the text's (kept, the written variables in
the order of their bindings, opened). At most the parts times (the written
variables + 2) rounds, each the paths times the parts checks. A check a
budget stopped is that budget's error (LUS9002).

**Said by hand.** Every part can be written: a token the loop's list
states as an invariant is found at the entry and at each call and is not
carried (part A).

**The mutant of the oracle** that changes a carried part: `JoinSuccessor`
(`tests/oracle/mutants.rs`). It makes an argument of the `Natural` in a
carried binder's type one past what it was, in the join point's type and
its function alike; the kernel refuses it at the entry call.

**Unit 26c's door.** At a loop's head it is there: a call is a path that
waits (`Step::Turn`) on the head's gate (`heads::waited_on`), decided once
the body is walked (`heads::decide`), and the call is then made where it
stood with the tokens its path recorded (`heads::path`, `answers`). At a
`match` half of it is: what opens is now read at the decision over every
end (`meetings.rs`, `decide`), but which token answers at an end is still
read when that end is walked (`answered`), before any wake; a meeting
that waits for its paths' claims is not built.
