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
- [x] **B, the head as a meeting**: landed with its meetings with every
  pair. What exists is in `compiler/architecture.md` (Where paths meet,
  the head of a loop), the elaborator's `CLAUDE.md` (`heads`), and the
  tops of `heads.rs` and `loops.rs`.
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

1. **fill.** On `main` now (after B), `cells()` is LUS2001 (bare: a
   refusal made bare by an attempt given up) where `cells(access = _)`
   passes; `syntax.md`, Holes, makes the two one ("`_` in the place of a
   token is no hole"), so the defect is two paths. Written `_` is a
   `Purpose::Token` unknown the stage of the search answers where the
   statement ends, its type whole. Left out, the invariant is given last
   and answered at `OthersWalked` (`tokens::answered_last`), at
   `Access(buffer, .Initialized(_))`: the content still an unknown there,
   so the search matches by the address alone and answers with the
   loop's binder `access`, whose content is the one before the write.
   Making `answered_last` meet the binder's type through
   `expression::checked` changes nothing alone. What the `_` is, and
   whether a token given last whose type holds what the statement's end
   settles should wait as `_` does (one path), is the next step. The
   older notes: in
   `call.rs`, `left_out`, a token found last is checked as a `_` written
   there is (`expression::checked`, which casts along a fact), which made
   `cells()` pass before B; and in the prelude,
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
2. **The search behind one door.** The comparison is done: a comparison
   as it stands is the door (`heads.rs`, `compared_where_it_stands`, over
   the kernel's `AsItStands`), and the yes or no that reads a part not
   decided as apart is private to the kernel. What is left of the door:
   - a decision that waits (`tokens::prove`): keeping every part its goal
     holds where it is blocked keeps one a meeting opens
     (`tokens/meetings` through a loop). The decision's answer as the
     comparison's: `Quietly::Blocked(on)` keeps what `on` reaches and
     decides again, in place of the coarse `where_it_stands` around
     `same_argument`;
   - a reader that matches a value's shape by hand where an unknown may
     stand (`Shape::Unknown`, `force` then a `match`): no line names it.
     With item 3 the address is a part, so `addresses::read` and
     `is_open` are such readers; read them through the door there.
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
Each item lands by `./land.sh` when it passes, alone or with one other
small one: `net=programs`, the structure test, and `net=meetings
pairs=all` where it changes how rules meet. The last landing deletes
this file and the entry of `plan.md`, what stays true placed next to the
code.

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
- A rewrite runs under no tuning: a decision of the head that followed
  the order of wakes showed only once the rewritten program stood in
  `tests/` (`loops/opened_parts`, held wakes). A program of the head goes
  in `tests/`, not only through `through-loop`.
- A part applied stands in terms by every writer (the signature, quote,
  the rules that copy a part's term), so what the decision leaves of it
  is settled where every term passes: the freeze writes an unknown
  solved to an erased function and applied as the body under the
  arguments (`luminus_terms`, `block.rs`, `redex`).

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

**Unit 26c's door.** Half of it is on `main`, at both meetings alike.
What a meeting decides is read once every end is walked: at a loop's
head a call is a path that waits (`Step::Turn`) on the head's gate
(`heads::waited_on`), decided once the body is walked (`heads::decide`),
and made where it stood; at a `match` what opens is read at the decision
over every end (`meetings.rs`, `decide`). Which token answers at an end
is still read when that end is walked, before any wake, at both: a call's
(`heads::path`, `answering`) and an end of a `match`'s (`answered`). A
meeting that waits for the claims of its paths is the one comparison to
build there, for both.

**The door (question 1).** The cause was the type of the answer: a
comparison as it stands gave yes or no where there are three answers,
and "waits on a part" came back as no. Where no opens a part (a
meeting, a head's decision) or proves less (the reading of a goal),
that is sound; where no chooses a move (the search), it is a wrong
answer given quietly. The search cannot wait on the part instead: its
moves stand in front of its statement and the rest of the body is read
under them, while a part is decided only once the whole body is walked.
So the third answer keeps the part, as `values.md` says of a step that
reads where it stands, and the door is the comparison itself, not a
run of the search given up: only the comparison runs again, it keeps
nothing where it answers no (no log, no move, no unknown), and it runs
at most once more for each part it keeps. What refuses the next reader
of `tokens/` or `meetings.rs`: the kernel's yes or no is `pub(crate)`,
so the elaborator compares only through the door, and the structure
test lists who reads the three answers and who asks
`converts_with_parts_open` (`DECIDERS`).

**Units 42 and 26c (question 3).** Unit 42 needs the head of a loop as
a meeting whose parts are decided over its paths, since a log carried
at a head is one more choice of a part (`heads.rs`, `Choice`) beside
the log rule of `meetings.rs`: on `main` since part B. With this
landing the comparison of both meetings is behind the door, which 42's
readers in `meetings.rs` ask. Nothing else of unit 41 is in its way.
Unit 26c needs a meeting decided once every end is walked, at both
meetings, with a call of a loop as a path that waits on its head: on
`main` since part B (`heads::decide`, `meetings::decide`). What it
builds on that is its own: which token answers at an end, read at the
decision in place of where the end is walked (`heads::path`,
`answering`; `meetings.rs`, `answered`), for both meetings. Item 3
makes the address of a carried token a part; a request of 26c that
reads it compares through the door like any other.
