# Unit 41: loops carry types

Branch `unit/41-loops-carry-types`. Rows: a3.18 (`tests/loops/token_invariant.lus`),
a3.24 to a3.27 (`tests/loops/tally.lus`), a2.13 (`tests/loops/exit_opens.lus`),
a3.29 (`tests/loops/fill.lus`). With them: the blame of a call that does not fit
(`tests/loops/telescope.lus`, unit 22), a binding that shadows a written
variable passed at a call (unit 12), a `match` with `break`s inside an
expression (unit 62), the 24g items (a token given back in a label's entry, a
token in a field of a carried local), a call that comes back in a `tracked`
function, and `loops.rs` split into writes, labels and loops (`s3 f9`).

## State

- [x] **A, the entry finds the invariants** (`main` 323c2049b): a3.18.
- [x] **B, the head as a meeting**: landed with its meetings with every
  pair. What exists is in `compiler/architecture.md` (Where paths meet,
  the head of a loop), the elaborator's `CLAUDE.md` (`heads`), and the
  tops of `heads.rs` and `loops.rs`.
- [x] **Unit 22's item**: a call of a loop that does not fit is blamed at
  the call (`loops.rs`, `Jump::call`; `tests/loops/telescope.lus`).
- [x] **fill** (a3.29): `tests/loops/fill.lus`. A proposition is never given
  last for being read by a binder given last (`call.rs`, `GivenLast::answer`),
  and one left out whose type holds no unknown is answered where it stands
  (`call.rs`, `left_out`; `unify.rs`, `answered_where_it_stands`).
- [x] **Unit 12's item**: a binding that hides a written variable is
  passed over at a call (`writes.rs`, `hiding`, `current_local`;
  `tests/loops/hidden.lus`).
- [x] **Unit 62's item**: settled, no change. The take-up in
  `expression.rs`, `checked` (`unify::part_ends`), is the general rule
  that a part ends where it meets its type. Without it 13 programs fail in
  seven folders (actions, constants, termination, memory, meetings and
  five of loops), so it is not a patch for loops.
- [x] **The split of `loops.rs`**: `writes.rs` (a write, a part that
  writes, the ends of a part), `labels.rs` and `loops.rs`.
- [x] **A call that comes back in a tracked function**
  (`tests/loops/comes_back.lus`): `loops.rs`, `comes_back`; a join point
  takes the kind of the code where it stands (`Check::kind_here`).
- [ ] **C**: the 24g items (half of the first holds:
  `tests/loops/label_entry.lus`).
- [ ] **The address, the part and the type arguments** of a carried token
  as parts (below).

## What is left, in order

1. **The readers that take a value apart by its shape** (land before
   item 2, which makes more of a token's type a part). Two pieces are
   left of the door:
   - a decision that waits (`tokens::prove`): keeping every part its goal
     holds where it is blocked keeps one a meeting opens
     (`tokens/meetings` through a loop). The decision's answer as the
     comparison's: `Quietly::Blocked(on)` keeps what `on` reaches and
     decides again, in place of the coarse `where_it_stands` around
     `same_argument`;
   - the readers by shape. Round 4 built the door and reverted it,
     since a conversion of every reader at once is wrong. The door: a
     module `shapes.rs` with `known(check, value) -> Elab<(KnownShape,
     Value)>`, `KnownShape` the kernel's `Shape` without `Unknown`;
     where the head is an unknown, bare or applied (a kernel reader of
     `State::flexible`, `Check::unknown_at_head`), it keeps a part of a
     head that waits (`heads.rs`: `any_waits && kept_rested(&[u])`) and
     reads again, else `Err(Stop::Refusal(Refusal::Stuck(u)))`. With
     every reader but unification, meetings, the printer and those that
     name `Shape::Unknown` on purpose moved to it, `net=programs` gave
     LUS9003 ("did not wait") 1511 times and did not end within five
     minutes (some program loops; not found). A `Stuck` that leaves a
     rule's walk is a fault, not a wait (`elaboration.rs`, `blame`): a
     step waits only before its rule begins (`walk.rs`). Ranked by the
     reader that met the unknown, over the part of the run that ended:
     `expression.rs`, `initialized`, 1917; with it read as it stands,
     `expression.rs`, `check_form` (is the type expected a sort), 1917;
     then `cases.rs`, `constructor_head`, 8, and `tokens/mod.rs`,
     `buildable`, 6. The first two ask the type an expression is checked
     against, for every expression: "is a `Content` expected", "is a sort
     expected". Where that type is an unknown the rule's own answer is
     no (`memory.md`, a `T` where a `Content(T)` is expected), so they
     read as they stand and are listed so. So the work is by question,
     not by site: for each of the six questions (the survey, round 4
     question 2), a reader by question that says, by its type, whether
     it reads as it stands (the type expected, which a later step does
     not reopen) or where the step stands (a value taken apart, a choice
     of a move), the second over `known`; then each site asks one, one
     question at a time, `net=programs` after each, and the kernel's
     `shape` listed in `DECIDERS` with who may read it as it stands.

2. **The address, the part and the type arguments.** `syntax.md` says only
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
   The door for a reader by shape (question 2 of round 3). The elaborator
   asks `Check::shape` in 141 places. A reader that matches
   `Shape::Rigid(..)` and sends the rest to `else { return Ok(None) }`
   takes an unknown head for "no constructor, no address". It never names
   `Shape::Unknown`, so a scan for that pattern does not catch it, and Rust
   cannot make a `let ... else` handle a variant. What can refuse it is a
   type with no unknown in it. Readers get a shape whose head holds no
   unknown: where the head is a part of a head that waits, it is kept
   (`kept_rested`) and read again; where it is another unknown, the
   reading stops with `Refusal::Stuck`, which `?` carries to the driver
   as a wait and no `else` can swallow. Unification, meetings and the
   head read the head as it is, through the kernel's present `shape`,
   which becomes `pub(crate)` beside one public reader listed in
   `DECIDERS` with who may ask it, as was done for the comparison. The
   risk: readers that now answer "none" at an unknown and are right to
   (the search, which waits at the end of its statement) would wait
   instead. Read each of the 141 for which of the two it is before
   changing the type.
3. **24g** (`scratchpad/foundation/audit/owed.md`, 24g).
   - A token the entry of a label gives back reaches the label's body
     where the loop carries it (`tests/loops/label_entry.lus`). A token
     the entry makes, which nothing before it held, does not: below,
     `finish()` is LUS2002, since no `Mark(5)` is in scope. The cause:
     the label's signature is fixed before its entry is walked
     (`labels.rs`, `label`, `label_signature`: written names, the value,
     `handed_to_label`), and its ends have no meeting (`Ends { meeting:
     None }`). Round 4 tried the label with one parameter, the meeting's
     result: the entry's ends meet (`meetings::begin`, the label set on
     the meeting), an end checked against the type of the sequence waits
     on the meeting's result where its own type is known, `give` builds
     the tuple at the result and calls the label with it, walked apart,
     and the body opens the parameter with `writes::opened`. The program
     below then finds the token, but the one tuple breaks termination:
     the measure reads each parameter of a label as what the entry's
     calls gave it (`luminus_kernel`, `join.rs`), and a tuple hides that
     (`tests/loops/after_a_jump.lus`, LUS5005 four times, a fault
     "Recursion", and `in_an_expression.lus`). The next design keeps a
     parameter for each field: the label's type is an unknown function
     type when the label is bound, solved at the meeting's decision to
     the fields of the result (written names, the value, what is used
     once after, the opened parts erased, the tokens), as the opened
     binder of a head is solved (`heads.rs`, `opens`); every end waits
     on the meeting, so no call reads the label's type before. The
     kernel's label rule must then read its binders only at
     `LabelBinding::entry`, after the entry; to check first. With a
     parameter per field the body opens nothing: the parameters are
     entered as today, the tokens by the names of what they stand for
     (`meetings::opened_fields`).
     ```
     Mark = tracked type (n: Natural) { Made };
     external finish: function (n: Natural = _, mark: Mark(n) = _) -> u64;
     external make: function () -> (mark: Mark(5));
     made_in_entry = function (start: u64) -> u64 {
         n = start;
         loop walk {
             match 0 < n {
                 .No { walk.break(0) }
                 .Yes { make(); }
             };
             finish()
         }
     };
     ```
     With the one-tuple label this program also said LUS4001, "`_` is
     used once, and a path ends without using it", at the `.No` end;
     not followed further.
   - A token in a field of a carried local, spent by a use of the field,
     is passed whole (`writes.rs`, `carried_operand`). A program to start
   from, not run yet: a local `held = make()` of `(mark: Mark(0), count:
   u64)` the loop carries, `look(mark = held.mark)` in the body, then
   `walk()`; today the call passes `held` whole (LUS4001).
4. **An exit of a loop whose head waits, in a branch no value reaches**,
   is LUS2002 ("nothing fixes the type this reads") at the exit's value,
   where code runs too. `rows-behind-name` makes one of
   `tests/loops/comes_back.lus`, `tracked_count`; its failures are owed
   in `tests/meetings/waits.txt`, "unit 41". The narrowest program
   (where code runs, the layout errors aside):
   ```
   Count = free type { None, More(less: Self) };
   Steps = tracked type (n: Natural) { Made };
   external step: function (n: Natural = _, steps: Steps(n) = _) -> (steps: Steps(n));
   external done: function (n: Natural = _, steps: Steps(n) = _);
   written = function (n: Count, steps: Steps(0)) -> Count {
       m = n;
       counted = loop walk {
           match m {
               .None { m }
               other { match other { .None { m }
               .More(less) { mutable m = less; step(); walk() } } }
           }
       };
       done();
       counted
   };
   ```
   It needs the parts (with `Steps` of no index it passes) and the end
   no value reaches (with `.More` straight under `match m` it passes).
   The unknown left open is one the kernel makes (`Purpose::Made`) under
   the refinement of that branch, while the end's value is bound in front
   (`meetings.rs`, `named_value`), before its step waits; the end then
   gives the refutation and its value is never read. The binder of the
   opened parts is already passed over by `never_built` (`unify.rs`).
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

**Fill's two paths (question 2).** The rule of `language/` is the path
of a token left out: `syntax.md` makes `_` in the place of a token a
request to the search, and `tokens.md` (Where the search runs) answers a
request where its statement stands, waiting for its end only where it
mentions an unknown that is no open argument of its call. The second
path was a second copy of "left out": a call over operands, which a
call of a loop is, counted only a missing operand, so a `_` there was
an unknown answered at the end of its statement with no move. One
function says it now (`expression.rs`, `left_out`), and the structure
test lists every reader of a `_` (`DECIDERS`). Which programs change: a
call over operands (a call of a loop or of a label, a call the checker
writes from entries) that gives a token as `_` is now searched where a
token left out is, with the moves a search writes (a cut, a mend, a
cast, a split), where before it took a token only as it stood: such a
program is accepted where it was LUS2002 or LUS3002. No program of
`tests/` changed its answer.

**Fill's last cause (round 3, question 1).** The rule is `syntax.md`, A
proposition left out: a proposition waits for the end of its statement,
after the tokens, only "where its type holds an unknown"; one with none
is answered by decided arithmetic or a hypothesis in scope, and "any
proof says the same", so no token's search can fix it. `i_ok: next <= n`
at `cells()` holds no unknown, so it is answered where it stands, and the
access found there reads its proof. The kernel had given it last because
`access`'s type reads it, inside the proof of the array's length; a type
reads a proof for nothing but that it is one, so `GivenLast::answer` no
longer gives a proposition last for that. A proposition whose type reads
a binder given last still goes last, as the text says. The second way (a
list seen as an array written with a length proof found where the proof
stands) is no rule of `language/`: it is what a move needs where such a
proposition went last and the move must name its proof in front, which
no program of `tests/` reaches; it would be a `ProofPart` of its own.
What refuses the defect where it is written: the kernel refuses a part
written in front that was made deeper than its statement (`typing.rs`,
`statement_term`, `Misplaced`), but fill never got there. The search
asked decided equality over a request that named the variable standing
for `i_ok`, and the proof could not be written at the hole. Quote's
escape there means "cannot write it here" (447 times over the programs,
all legitimate), so the answer came back "not proved", and that read as
LUS3002. Now the search's comparison of an argument a request fixes
refuses an argument that names a variable standing for a binder given
last before it decides (`request.rs`, `compared_same`,
`tokens::names_given_last`): no proof of it can stand in front. That is
LUS2002 at the call ("found only by a move the checker cannot write
here"), not a wrong answer read later.

**Round 3, questions 2 to 4.** Question 2, the door for a reader by
shape: not built. The design is in item 2 above: readers get a shape
whose head holds no unknown, and the kernel's present `shape` becomes
`pub(crate)` beside one reader listed in `DECIDERS`. Question 3, where
the address and the part part from `syntax.md`: not reached. The two
cases are in item 2, and the design follows the text. Question 4: every
landing of this round merged `origin/main` first; a03f53f2d, where
`is_open` and `given_last_in` became one walk, met `names_given_last`.
The two answer different questions (whether unification can fix an
argument, and whether an argument names such a variable at all), so both
stay.

**Round 4, question 1: items 1 and 2.** Two pieces, and item 1 lands
first. Item 1 alone changes no answer on `main` but where a reader took
an unknown head for "no constructor, no former": there it now keeps a
part of a loop's head or waits. Item 2 makes the address, the part and
the type arguments of a carried token parts, so more readers meet a part
at a head; landed first, each of those readers would answer "no" there
quietly. After item 1, a reader another unit adds in `tokens/` or
`meetings.rs` (35, 38, 42, 48) reads through the readers by question, and
one that asks the kernel's `shape` by hand fails the structure test after
its merge, as the comparison does now.

**Round 4, question 2: 141 places.** A read-only survey of the 140 calls
of `Check::shape` in the elaborator: about fourteen are unification,
meetings, the printer and writing back, which read every variant; the
rest ask some six questions: is this a call of a former or member and on
what (41), is it a call of the member a role names (18), the
constructors of a type (13), is it a former declared and its key (8), a
stuck call's head (9), the constructor of a value and its fields (7), and
the kind of a type, a sort, a function type or a tuple type (18). About
112 send an unknown head to the `else`. Helpers that answer one of these
exist already in several copies (`cases::former_of` and
`unify::head_of`; four copies of "same former"; `is_address_type` and
`is_pointer`). So the structure is a handful of readers by question over
one door, and the shape with no unknown in it is needed by those readers
only.

**Round 4, question 3: the label's entry.** It is one more caller of the
one meeting, with no case of its own but where its result goes: a
`match`'s ends give the tuple, which the statement opens; a label's ends
give the call of the label with the tuple, which the label's body opens.
So an end of a label's entry is checked against the type of the
sequence, which is known, and waits on the meeting's result, which is
not: an end waits on the type it is checked against where that is open,
else on the meeting's result. The label then has one parameter, the
meeting's result, and its body opens it as `writing_part` and a loop's
statement do (`writes.rs`, `opened`). Unit 26c's press (a request
that waits, pressed where its path meets another, `tokens::pressed`, in
`meetings.rs`, `met`, and `heads.rs`, `path`) and unit 38's (every path
reached by no value) are changes of the meeting, which a label's entry
then has as a `match` has;
unit 42's log carried at a meeting is one more field of the result, which
the label's body opens with the rest.

