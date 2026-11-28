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
- [x] **The readers by shape** (`main` b0dd9a864): `shapes.rs`, one reader
  for each question, each told where it reads (`Stands`); the structure
  test lists who else reads the kernel's `shape` (`DECIDERS`, `.shape(`).
- [x] **An exit of a loop whose head waits, in a branch no value reaches**:
  gone with unit 38 (`meetings.rs`, `End`); `loops/comes_back.lus` under
  `rows-behind-name` holds it.
- [x] **The address and the part** of a carried token as parts
  (`tests/loops/address_and_part.lus`): a rule of the kernel whose
  premises are parts rests where its reading of a part meets an unknown
  (`PartStep::Rests`), and its one driver keeps through the door; a
  token whose address starts from a part is kept under no root
  (`Root::Waiting`); `is_whole` answers through the door.
- [x] **A request whose address is left out** (`tests/tokens/open_address.lus`):
  an open address chooses nothing; the request is answered as a former
  with no address is, all its answers at one address
  (`tokens/address.rs`, `at_open_address`).
- [x] **The facts of tokens under a head that waits** (`main` b8fc6823e):
  the closing run failed at ded008eb9 (the address and the part) on
  `tokens/what_the_checker_knows` under `through-loop`; the one reader by
  root reads the tokens kept under no root, the reader by term the parts
  not decided (`unify.rs`, `tokens_at`, `Side::Waiting`).
- [x] **Three defects a type argument as a part showed** (branch
  `unit/41-type-argument-part`, `tests/loops/written_cell.lus`): a cell
  asked empty is forgotten without reading it (`tokens/moves.rs`,
  `content_taken`); the facts read a record opened into names through its
  names (`unify::read_through_names`); the index of the scope is filled
  aside from the reading that asks it (`kept.rs`, `aside`), the shortcut
  that answered `halved` otherwise.
- [ ] **A type argument as a part** (below, 1).
- [ ] **C**: the 24g items (half of the first holds:
  `tests/loops/label_entry.lus`) (below, 2).

## What is left, in order

1. **A type argument as a part.** `loops.rs`, `parted`: a part is every
   argument but a type (`parts.push(!matches!(..., Value::Sort(..)))`).
   With every argument a part (`parts.push(true)`), on the branch's three
   fixes and the two below, every program of `loops/`, `tokens/` and
   `memory/locals` passes under every tuning, and so do all 487 programs.
   What `T` did in `stored` was no opening: keeping `T` through the door
   woke the exit's step that gives its tuple (`meetings::give`) before the
   exits' meeting was decided, since it waited on the unknown the type of
   the end waits on, here `T`, and `give` found no decision (`Malformed`).
   It must wait on the meeting's own result, which only the decision
   solves (`meetings.rs`, `end`: `waits_on(result)` before
   `waits_on(expected)`). Second, `heads::holds` compares a part only
   where the type of its place at the call converts with the candidate's
   (item 3 below).
   What stays: where `T` opens, a part whose type names it opens with it,
   and its field must be typed over `T`'s field. The opened binder is a
   tuple typed at the entry (`opened_tuple`), so `grows` with `T` a part
   is LUS9003 ("gave an unknown a value it may not hold"). Tried: the
   opened binder's type is the gate itself, solved by the decision to the
   telescope (each field the type of its place read over the arguments
   before it, an opened part as its field, any other as its value at the
   entry), in each round's attempt and at the end. It breaks readings in
   the body: a part a step keeps can no longer be solved while the
   binder's type is an unknown (`solve_to_spine` waits), and `stored`
   and `halved` become LUS4008 ("not of one type"). The next design to
   try: one erased binder per part in place of one tuple, each typed over
   the parts before it through their unknowns, each unknown a function of
   the written variables and the part binders up to its own, so the
   binder types are known terms and the decision only solves unknowns.
   Programs, beside `grows` below: `stored` (LUS2001 at the call),
   `memory/locals`, `halved` under every tuning.
   A type argument that changes each turn (`grows`) passed the budget of
   steps on `main`, whether `T` is a part or not. Measured: every sample
   of the run's stack is in one comparison of the head's decision
   (`heads::holds`, `same_part`): the part `x` at the call is `[x]`, a
   `List(Natural)`, and its candidate `0`, a `Natural`. Two values of two
   types, which conversion reads as numbers (`linear_one`, `layers`,
   `cancelled`) and never ends: with `--budget steps=N` for N of 1, 4 and
   16 million, the run stops at N each time. The loop is walked once and
   nothing is walked again for each turn. Now `heads::holds` compares a
   part only where the type of its place at the call converts with its
   candidate's, and a call gives the field of a part that does not open
   its value at the entry (`opened_values`): with `T` no part, `grows` is
   LUS2001 at the call (`tests/loops/type_changes.lus`).
   ```
   external Box: function (T: Type, x: T) -> tracked Type;
   external grow: function (T: ghost Type = _, x: ghost T = _, b: Box(T, x) = _)
       -> (b: Box(List(T), [x]));
   grows = function (limit: u64, b: Box(Natural, 0))
       -> (U: ghost Type = _, y: ghost U = _, b: Box(U, y) = _) {
       i: u64 = 0;
       loop again {
           .Yes = i < limit else { .No { } };
           grow();
           mutable i = i + 1;
           again()
       }
   };
   ```
   A write at an address that decided equality proves the access's
   (`b` with `Equal(b, a)` in scope) still keeps the content: the cast
   written in front reads it, though it stands alike on both sides
   (`casts.rs`, `cast_where_equal`, `solved_beside` through the door).

2. **24g** (`scratchpad/foundation/audit/owed.md`, 24g).
   - A token the entry of a label makes, which nothing before it held,
     does not reach the label's body: below, `finish()` is LUS2002. The
     label's signature is fixed before its entry is walked (`labels.rs`,
     `label`, `label_signature`), and its ends have no meeting (`Ends {
     meeting: None }`).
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
     The design, read against `main` after units 38 and 26c: the entry of
     a label is one more caller of the one meeting, and what an end gives
     is the only difference. `meetings::give` builds the tuple of the
     written names, the value, what is handed, the opened parts and the
     tokens that cross (`call::tupled`); an end of a label's entry gives
     the call of the label over the same operands (`writes::call_with`).
     The meeting's result, an unknown type made at `meetings::begin`, is
     for a label the label's type, solved at the decision to the function
     type of those fields to the type of the sequence (`result_type` with
     `function_type_driven` in place of `tuple_type_driven`), so the
     label has one parameter for each field and termination reads each
     as today (`luminus_kernel`, `join.rs`). The label's body names the
     tokens by what they stand for (`meetings::opened_fields`).
     What the kernel must change: `DeclaringLabel::answer` opens the
     label's telescope to count its parameters and fit its result, and
     `LabelTyped::bound` makes room for them, both before the entry is
     walked. They move to `LabelBinding::entry`, which already may wait
     (a comparison of the entry's type), and `LabelEntry::ends`: the
     label's name is bound with its type an unknown, and nothing reads
     its binders before the entry's meeting is decided. The kernel's own
     run reads a known type at the same step, so its walk is unchanged
     in what it accepts.
   - A token in a field of a carried local, spent by a use of the field,
     is passed whole (`writes.rs`, `carried_operand`). The program, which
     the text accepts and the compiler refuses (LUS4001 three times: the
     token `look` gives back is not passed, `held.mark` is used on one
     path and not the other, `held` is used again at the call):
     ```
     Mark = tracked type (n: Natural) { Made };
     external make: function () -> (mark: Mark(0), count: u64);
     external look: function (n: Natural = _, mark: Mark(n) = _) -> (mark: Mark(n));
     external finish: function (n: Natural = _, mark: Mark(n) = _) -> u64;
     in_a_field = function (start: u64) -> u64 {
         n = start;
         held = make();
         fuel = every_natural_is_accessible(n = natural(n));
         loop walk {
             .Yes = 0 < n else { .No { walk.break(finish(mark = held.mark)) } };
             look(mark = held.mark);
             mutable n = n - 1;
             mutable fuel = fuel.below(_);
             walk()
         }
     };
     ```
     The call is to pass the record of `held`'s fields, each as it stands
     on the path: `count` as it was, `mark` the token the search finds
     where `held.mark` was spent (`carried_operand`, as a token spent and
     given back is found for a carried token itself).

Each item lands by `./land.sh` when it passes: `net=programs`, the
structure test, and `net=meetings pairs=all` where it changes how rules
meet. The last landing deletes this file and the entry of `plan.md`,
what stays true placed next to the code.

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

**Round 5, question 1: a reader for each question.** Before: no
question had one reader; each was read inline, with copies
(`cases::former_of` and `unify::head_of`; `meetings::same_head`,
`some::same_former` and the comparison in `request::matched`;
`addresses::is_address_type` and `operators::is_pointer`;
`cases::bounds` and `cases::inverse`; the sort test of `some.rs` twice).
After: the six questions are three readings of the kernel's `shape` and
the lookups after them. The member at a value's head, its constructors,
whether it is a former declared and the constructor of a value are
`shapes::called` (and `called_as_it_stands` for a rule's reading that
answers the kernel's refusal), then `Elaboration::constructors`,
`operators::is_former`; a call of a role's member is
`roles::library_call` (as written, rigid or waiting) or `called` with
`operators::plays`; the member a value is a call of, rigid or waiting,
`shapes::member_called`; the kind of a type `shapes::kind`; a stuck
call's head `shapes::stuck`; a literal `shapes::literal`. The structure
test lists the 40 places that read `shape` by hand, each with why.

**Round 5, question 2: the wait.** A `Stuck` that leaves a rule's walk
is a fault everywhere, and rightly: a step waits before its rule begins
(`walk.rs`, `Check::waits_on`), since inside it the rule has written
terms and counted uses. So no reader by shape waits. Each reads as it
stands or where the step stands, a value its caller must give
(`shapes::Stands`); where the step stands it keeps a part of a loop's
head its reading rests on and reads again, the one thing a step that
cannot wait may do; any other unknown is answered "none", as before,
and a step that could wait on it asks `waits_on` before its rule. The
readers that name an unknown to wait are listed in `DECIDERS`. Item 1
above is the same answer one level down: a rule of the kernel that
reads a part refuses `Stuck` inside its walk, so its driver keeps the
part before it hands the value to the rule.

**Round 5, question 3: the label's entry.** Yes, read against `main`
after units 38 and 26c: `meetings::give` builds the tuple of the
written names, the value, what is handed, the opened parts and the
tokens; an end of a label's entry gives the call of the label over the
same operands. The rest is in item 3 above, with what the kernel must
change.

**Round 6, question 1: one place for the drivers.** Every rule of the
kernel that reads an access's address or part from a part it is handed
(the cut, the mend, the address of a field; a list, an array, a view,
its moves, a tag, a cast, an `ap` and `decided` read none yet) is a
rule whose premises are parts, and the elaborator has one driver of
those, `parts::driven`: one place. Calls (`moved_through`) compare and
wait and needed nothing. What says it by a type is on the step, not the
value: a value that passed the door cannot be a type of its own, since
the door keeps only what a reading rests on, and a token's address is
in its type whether a rule reads it or not (keeping every part a value
mentions keeps the address of every access cut, which is the program
item 1 opens). So a rule reads each part before it takes it
(`Parts::reads`, writing nothing), hands what it read to the step that
takes it (`Parts::Read`), and where the reading meets an unknown the
step answers `PartStep::Rests` with the part held. The driver must
match it: a new driver does not compile until it says what it does with
a reading that rests, and the step cannot refuse for one.

**Question 2: "an access is not whole".** It was `Check::is_whole`, a
comparison as it stands read two-valued: "not decided" came back as
"not whole". The kernel now refuses with the unknown it waits on, and
the elaborator reads it through one reader where the step stands
(`heads::is_whole`, `DECIDERS`). The arithmetic of parts reads a part
not decided as an atom; a goal over one waits and is pressed as any.

**Question 4: the pointer walk.** `followed` in
`tests/loops/address_and_part.lus` was accepted already: an address the
entry wrote over a written variable followed it. What the item makes
possible: an address a call changes that no step searches for opens
(`walked`), and a part changed each turn opens (`halved`, refused on
`main` with LUS2001 at the call). Where the entry wrote the address
over a local the loop does not write, `p = start`, a search at `p`
keeps it at `start`, as `language/values.md` says of a step that reads
a part where it stands (`started`, LUS4008).

**Round 6, question 3: the type argument.** Not settled; item 1 above
says what was measured. One part's solution does hold the other: the
content's unknown is of `Content(T)` over `T`'s unknown, and the
opened binder's field for it is of `Content` at the entry, so `T`
opened leaves the content a field whose type names a `T` that is no
longer what the field says. The order that decides the parts of one
token is the former's telescope, and nothing says it yet: the opened
binder's type is fixed before the body.

**`started`: an address copied to a local before a loop.** `p = start`,
then a loop that writes `p` and searches at it, is LUS4008 at the first
search: the search reads the address part where it stands, so the part is
kept at its first candidate, `start`, and inside the body `p` is a binder
no hypothesis ties to `start`. To be accepted the program carries the
variable the access's address was written over: `mutable start = next`
in place of a copy, as `followed` does. The message does not say it: it
names two addresses neither the same nor apart, not that the head kept
the address at `start`. The text refuses a program that is plainly right:
`values.md` keeps a part a step reads "its value at the entry", the first
candidate, even where the step's own comparison names a later candidate
under which it holds at every turn (`p` follows the written `p`, whose
value at the entry is the address). A rule that keeps the first candidate
under which the step's reading holds (kept, then each written variable in
the order of their bindings) is decided where the step stands, reads no
order of calls, and would accept `started`; a call that gives the part another
value still does not fit. News for the owner of the project.

