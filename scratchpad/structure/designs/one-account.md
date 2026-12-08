# The second account of the count

Measured on `aae61ccb5` (2026-12-07). The crates by their names of that
day: the count is `luminus_rules_use_count`.

The search asks what the path to where it stands spent. It reads the
count's log through an index (`paths/index.rs`). The count judges the
finished statement by its replay (`replay.rs`, `replay/uses.rs`). The two
share the fold of `skeleton.rs`, `spends`, `held_through` and
`held_bound` (`paths.rs`), and no more.

The scripts and the three smallest programs are in
`scratchpad/structure/one_account/`. `prints.patch` is the tracing used
to read each case: it prints each answer the search left, each check of
it, and the log of each member, under `ONE_ACCOUNT=1`. It is applied by
hand and taken off after. `parted.py` lists the checks that part in a
trace. `rebuild.py` makes whole programs out of what a failing meeting
prints. `trace_all.sh` checks each of them with the prints on.

## 1. Why the two part

The 19 programs under `pairs=all`, before any change: 2,824 checks, 235
fail, every one LUS9003 (39 s). The 235 have three causes. Two are the
same defect seen twice.

| Cause | Checks | Programs | Which reading is right |
|---|---|---|---|
| A. A part placed nowhere is checked at the end of the member | 145 | `variant_cells` 69, `match_address` 64, `address_of_no_name` 6, `address_of_a_path` 6 | the search's |
| B. A `match` put in front begins in one record and ends in another | 84 | 14 programs, 6 each: the 10 of `memory/` and 4 of `tokens/` in `failing.md`, all but `an_address_fixed_later` | the count's |
| C. A mark is compared with a use by its number in the log | 6 | `tokens/an_address_fixed_later` | the count's |

How each count was taken. A: the one line below, applied by hand to the
19 programs, takes the 235 to 90, and the 145 it clears are the four
programs named. B and C: each of the 90 failing meetings was rebuilt
into a whole program (`rebuild.py`) and checked with the prints on. All
90 say LUS9003 alone. 84 have B's mark: the index's fold of a record
met the end of a `match` it had not seen begin, and the search said "not
spent" where the count says "spent". The other 6 are C: no such fold,
and the search said "spent" where the count says "not spent". A, B and
C are each one shape across all their checks, but only A was checked by
a fix.

### A. A part placed nowhere (145)

`one_account/part_placed_nowhere.lus`, from `match_address.lus`:

```lus
read_tag = function (at: Pointer(Box), v: ghost Box, held: Access(at, .Initialized(v)))
    -> (n: u64, held: Access(at, .Initialized(v))) { match meeting_where() { .Here {
    match at { .Full(value) { (n = 1, held = _) } .Empty0 { (n = 0, held = _) } }
} .There { match at { .Full(value) { (n = 1, held = _) } .Empty0 { (n = 0, held = _) } } } } };
```

LUS9003 at `.Empty0` of the first row. The walk of the subject `at` of
the second inner `match` is a part walked apart. A rule takes it as an
address and gives the part up: it is placed nowhere (record 95 of the
trace). The search's choice for a token there was asked while the last
event was in that part. So the answer waits for the part to be read
(`Answer::walked_apart`, `answers_due`). No record reads a part placed
nowhere. The answer is then checked where the member ends
(`run_engine`, "A part walked apart that no record read"). There the
count stands after the outer `match`, whose rows both used `held`. The
search asked inside the `.There` row, where the `.Here` row's use is on
no path (`language/syntax.md`, `match`, Usage: "Usage is counted per
branch"). The search said "not spent". That is right by the text. The
check read the wrong point.

The cause is in the certificate. A part placed nowhere holds nothing
counted (`record_counted`). So an answer that waits for it is checked
at its own point, as if the part held nothing. The line, in
`answers_due`:

```rust
.is_none_or(|part| engine.read.contains(&part) || (self.said(part) && self.placed_at(part).is_none()))
```

### B. A `match` in front across two records (84)

`one_account/match_in_front_across_records.lus`, from `memory/fields.lus`:

```lus
left_of = function (at: Pointer(Pair), value: ghost Pair, held: Access(at, value, part = _)) -> (got: u64, held = _) {
    match meeting_where() {
        .Here { match meeting_where() { .Here { (got = at.left) } .There { (got = 0) } } }
        .There { match meeting_where() { .Here { (got = at.left) } .There { (got = 0) } } }
    }
};
```

The read `at.left` cuts `held` (`language/memory.md`, The cut). The
moves write a `match` on the access in front of the statement. Its
branch runs to the end of the row it stands in. Its `Branches` and
`Branch` are logged in the record of the part walked for the read
(record 70). Its `EndBranch` and `EndBranches` are logged in the record
of the row (record 44), after the part was placed. The replay reads a
record where its `Part` stands. So it reads these events as one `match`
and the row returns.

The index runs the fold of `skeleton.rs` over each record alone. Record
44 sees one `Branches` and two `EndBranches`. It closes its own `match`
at the first. The second `EndBranch` and `EndBranches` find nothing open
and are dropped (`Skeleton::step` gives none). In the second inner row
an empty `match` on a type of no constructor ends the path. With the
inner `match` closed too early, that end reaches the outer row. The
index reads both outer rows as rows that never returned
(`RecordReach::dead`). Every use of `held` in them is "no use after the
match" (`in_dead_branch`). After the outer `match` the result's
`held = _` asks for `held`. The search says "not spent". The count says
"spent": each row used it. The count is right: a row returns where a
branch of its last `match` returns (`language/syntax.md`, `match`,
Usage).

The index's header states the assumption that fails: "a range is of one
record". A statement in front breaks it, and it is the moves that write
statements in front.

### C. A mark before a use of its own record (6)

`one_account/mark_before_a_use_of_its_record.lus`, from
`tokens/an_address_fixed_later.lus` under `through-loop` and a waiting
`match`: the request `consume(at = q)` waits for `?n`. Its moves are
walked later, and stand in front of its statement (`language/tokens.md`,
A request that waits: "its moves stand in front of its statement,
whatever was written after it").

The search answers at the mark of that part (`standing = Some(137)`).
Event 137 is in record 262, which is placed at event 69 of record 256. A
use the search counts is event 82 of record 256. In the order the count
reads, the mark stands at 69, before 82. The index compares the two by
their numbers in the log (`on_the_path`, `stands >= until`): 82 < 137, so
the use stands before the mark, and the token is spent. The count is
right: the moves stand where their part is placed.

`stands_for_later` moves a use of a part walked later to its mark. Nothing
moves the mark itself to where its record is placed in the record of the
use. The fix of this case alone compares the two in the use's record
(`position_in(check, until, record of the use)`), some ten lines.

### B and C are one defect

The count reads events in the order of placement. The index reads them
in the order of the log, and approximates placement by a fold per record,
the placements read again once their end is known (`settle`), and
`stands_for_later`. Each fix of the index since 29 November made the
approximation closer for one more shape (`ee1884c27`, `2ed7fde87`,
`06307e358`, `a721aece3`, `history.md`). B and C are two more shapes. A
is a defect of the certificate, not of the index.

## 2. The two readings, side by side

The questions, with what of the replay computes the same thing.

| Question (`paths/index.rs`) | Callers | What the replay has | Where the two read differently |
|---|---|---|---|
| `path_spent_for_choice` | `unify.rs` `spent_whole` | `Uses::spent_by` over the slot tree, read at `certify` | checked |
| `path_spent` | `writes.rs`, `heads.rs`, `mend.rs`, `crossing.rs` | `Uses::spent_by` | everything below, unchecked |
| `path_spent_before` | `token_facts.rs` | `Uses::looked`: the tick of a slot's binding and of its use (`born`, `used_at`, `earliest_use`) | the index orders by `Order`, a pair of log numbers; the replay by ticks taken in placement order |
| `path_spent_through_field` | `unify.rs`, `search/request.rs` | the slot of a record a pattern opened (`Uses::opened`), its fields as children | the index reads `Opened` events around each use; the replay keeps the opened slot |
| `path_opened_into_names` | `unify.rs` twice | `Uses::opened`, by the subject's event | no function asks it of the replay |
| `on_the_path`, `claim_on_the_path` | `unknowns.rs` `failed_before`, `waits/waiting.rs` | the engine's position: an event is on the path where the engine has read it and no branch it stands in has ended since | no function asks it of the replay |
| `path_bound_at` | `token_facts.rs` | `Paths::of_local`, `Binder`, and the tick `born` | the index gives an `Order`; the replay a binder number and a tick |

What the two compute alike, and where they differ:

- **Uses of a local.** The index keeps every use (`uses`) and filters at
  each question. The replay fills one slot a use and empties the slots a
  branch filled at its end (`branch_ended`). This is the additive and
  the subtractive account of Hughes and Orchard (below).
- **Fields read.** The index walks the `Projected` events around a use
  (`inside`). The replay walks the positions entered (`resolve`). Same
  events, two walks.
- **A local refined to a constructor.** The replay reads a use of the
  local through what the branch bound (`through_refined`,
  `refined_fields`). The index reads a field a pattern bound by its
  origin (`fields_of`, `fields_out_of`). These agree where the origin is
  a pattern. They differ where a branch refined a local that no pattern
  bound.
- **How a local is held.** The replay holds a binder as its class holds
  it where it is bound, inside the subject it is bound in, `ghost` where
  nothing is counted, `tracked` in a tracked function (`replay`,
  `Event::Bind`). The index asks `held_local` and `held_bound`, and
  reads no subject and no position. Two readings of one class.
- **Where control gets.** The replay runs `Skeleton` once, forward, in
  placement order. The index runs it per record, with ranges of dead
  rows beside it (`RecordReach`, `merge_dead`), and reads a placement
  again once its end is known (`settle`). B is here.
- **A part walked later.** The replay reads it where its `Part` stands.
  The index moves its uses to the mark (`stands_for_later`) and keeps
  the `match`es open at each mark (`open_at_later`). C is here.
- **A part not placed yet.** The replay does not read it: it stops at
  the first record in work (`count_finished`). The index counts what it
  holds as on the path (`counted`). Only the index reads such parts.
- **A binding whose end is not known.** The replay runs only once every
  class is known; a class that waits ends it with a fault. The index
  reads such a binding as one that does not end its path, and reads the
  log again from it once the end is known (`unsure`). Only the index
  reads such bindings.
- **A cut of the log.** The replay runs where no attempt is open. The
  index undoes what it read past a cut (`Undo`, the stamps). Only the
  index reads inside attempts.

The last three are why there is an index. The search asks inside a
statement in work, inside attempts, before every part is placed and
every class known. The replay reads none of that.

## 3. The lists of live tokens

There is one list, made again at each ask: `live_held_of`
(`luminus_checker_asking`, `unify.rs`). It takes the tokens of the
scope, the asking part's table by token head (`by_token_head`), and keeps
each that the index says no use spent (`spent_whole`, `spent_through_field`,
`opened_into_names`). On the way it applies rules of its own:

- a local that a loop's binder stands for is left out (`standing_for`);
- a field of a record a statement opened is the name it gave
  (`named_field`);
- a field under a record opened into names is no token of its own
  (`read_through_names`);
- a local with a value is read through the locals its value names
  (`live_tokens`, `local_value`).

What the loops and the meetings keep are copies of this list taken at one
point, and the decisions made on them:

- a loop's carried values, `handed_locals` at its entry (`loops/handed.rs`),
  and `live_held` again at the entry (`loops/entry.rs`);
- a meeting's `starts`, the tokens live where its paths began
  (`meetings/meeting.rs`), its `crossing`, fixed at the first end, and
  each end's answers (`meetings/crossing.rs`, `left`, `live_as`);
- `path_end.rs`, `heads.rs`, `call.rs`, `mend.rs`, `search/opened.rs`,
  `waits/waiting.rs`: one read each.

18 calls of `live_held`, `live_tokens` or `live_held_of` in 10 files.

Can the count answer in their place? Each rule of the four above is a
rule the count has already. A binder whose class holds it `tracked` and
whose slot or a part of it is unfilled is a live token. The children of
an opened slot are the names. A join point's body does not read a value
used once from around it (`JoinCaptured`), which is what `standing_for`
keeps. `refined_fields` reads a local as the constructor its branch made
it. So the reading can be the count's: "the live slots where the search
stands". What cannot be the count's are the decisions: what crosses a
meeting and what a loop carries are proposals, and the count judges them
when they are logged. They stay where they are. The 7 fixes of a token
held twice or dropped were the checker's reading wrong, not its
decisions. Seen by the count, each was a token used twice or never used
in a right program.

## 4. The moves to one reading

### What the sources say

Read on 7 December:

- **Cervesato, Hodas and Pfenning** (`reference/papers/pdf/cervesato-hodas-pfenning-resource.pdf`,
  pages 1 to 6). One context is passed in and what is left comes out,
  in the order the derivation is built (`RM1`, figure 2). The additive
  conjunction gives both premises the same input and asks them to leave
  the same output. That is the replay's `match`: each row starts from
  what the `match` started from, and the rows agree. There is no second
  account. The derivation is built in one order, and the context is
  read in that order.
- **Hughes and Orchard**, Granule's synthesis (`hughes-orchard-resourceful-synthesis.pdf`,
  sections 1 and 3). Subtractive: what is left. Additive: what was used.
  One calculus each, never both at once over one derivation. The index
  is additive: every use, filtered at each question. The replay is
  subtractive: one slot each, filled or not. Two accounts of one log.
- **Lean 4.** The elaborator's core (`Lean/Meta`) and the kernel are two
  implementations on purpose. The kernel checks the finished declaration
  (`Lean/AddDecl.lean`, `addDecl`), and a difference is an error said to
  the user, "(kernel) declaration type mismatch" (`Lean/Message.lean`).
  The elaborator never asks the kernel mid-way, and nothing keeps the
  two together but their tests. `lean4lean` exists partly because they
  can part (`reference/papers/lean4lean.md`). Our certificate is the
  same arrangement, with the difference that it names each answer.
- **Silicon** (`reference/repos/silicon`, `rules/Consumer.scala`,
  `Brancher.scala`, `Joiner.scala`). One symbolic heap. `consume` takes
  a state and gives the next to its continuation. A branch runs the rest
  of the method on its own state; a join is optional (`moreJoins`). The
  search consumes from the state that is the verification. No log and no
  second pass.
- **VeriFast** (`reference/repos/verifast`, `src/assertions.ml`,
  `consume_chunk_core`). The same, and the first matching chunk is
  taken. For an outside checker it writes the heap and `ConsumeChunk n`,
  the index of the chunk chosen (`rocq_writer.ml`). The checker replays
  the step on its own heap. The certificate is the choice, and the
  checker answers by a lookup in the state it holds.
- **The Iris proof mode** (Krebbers, Timany and Birkedal, "Interactive
  proofs in higher-order concurrent separation logic", POPL 2017,
  fetched to `reference/papers/pdf/krebbers-timany-birkedal-2017-proofmode.pdf`,
  section 4.1; `reference/repos/iris`, `iris/proofmode/environments.v`,
  `rocq_tactics.v`). The spatial context is a Rocq value (`envs`). The
  tactic finds a hypothesis by `envs_lookup_delete`, and the kernel
  checks the step by running the same function (`tac_assumption`,
  `tac_frame`: "this premise can be solved by computation"). One
  function answers the search and judges the proof. This is the shape
  the aim asks for.
- **salsa** (`reference/repos/salsa`, `function/maybe_changed_after.rs`,
  `deep_verify_memo`). A derived value is the one function applied, kept
  with the inputs it read, and checked against them before it is used
  again. Derived data is safe where it is the same function. The index
  is derived data of another function.

What none of them has is a search that runs in another order than the
derivation it builds. Silicon, VeriFast and Cervesato's system build in
source order, so one state read in that order serves both. Here parts
are walked apart, later, and given up, and the log is read in placement
order. That is why the index exists. It does not make a second function
necessary. It makes a second driver of the one function necessary.

### Whether one reading is possible

Yes, as one engine with two drivers, once `Paths` and `Uses` ask a class
where a use reads it and not where a position is entered (Account 4,
sized). The engine is the replay's `Paths`
and `Uses`, with the fold of `skeleton.rs`. The final driver reads each
finished statement once, as now. The search's driver reads on from
there, in placement order, to where the search stands, onto a trail of
its changes. Every question is then `Uses::spent_by`, or a lookup beside
it, on the engine where the search's driver stands. What the index holds
of its own goes: the uses list, `inside`, `fields_of`, the per-record
fold, the dead ranges, `settle`.

What stays two, by necessity, is what the search's driver reads that the
final one does not:

- a part not placed yet is read at the end of the record it was opened
  in, as `place_early` places one now;
- a binding whose class waits is read as one that does not end its path,
  and the driver goes back to it once the class is known, as `unsure`
  does now;
- inside an attempt, the trail is cut with the log.

The certificate then compares two runs of one function. Where they part,
one of these three changed after the answer: a part was placed elsewhere,
a class came out otherwise, or a cut was missed. Each is a fact about
the search, and the check names it. So the certificate stays.

**The cost, in events read.** Today the final run reads each event once.
The index reads each event once, again after a cut, and again after a
placement whose end changed (`settle`). Each question costs the uses of
the local and the records around each. With one engine:

- each event past the last finished statement is read once by the
  search's driver, and again after a cut: as the index now;
- a question is a walk of the slot tree under the path, as `spent_by`
  now, in place of a scan of the local's uses;
- a part walked later is placed before its events are logged. When its
  walk is taken up, the driver goes back to its mark on the trail and
  reads again what follows it in placement order. The index pays this
  only where the part's end changed. The engine pays it at every part
  walked later, since each use in it changes the slots after it. This is
  bounded by the statement in work, since the final run takes the
  statement off at its end. It is the one cost the move adds; move 3
  counts it (below).

This keeps the rules of `CLAUDE.md`: the cost follows the events of the
statement in work and the uses asked about; a part walked later is waited
on in place and read where it stands; an answer keeps the stamp of the
log it read; the search leaves the answer, and the check is a walk of the
slot tree.

The other way, a copy of the engine for each question, costs the state of
the member at each copy. That is the size of the scope for an operation
that touched one local. It is refused.

### The cost of going back, counted (move 3)

A count under `ONE_ACCOUNT_3=1` (`one_account/account3.patch`, read by
`one_account/account3.py`), taken off after. A mark is a part walked
later where something is counted (`count_stood`); a take-up is its walk
taken up (`count_resumes`); the events after a mark are those logged
after its `Part` when the walk is taken up.

| Run | Marks | Take-ups | Take-ups of one mark | Events after the mark: in all, median, 90th, most | Events before the mark: in all, median |
|---|---|---|---|---|---|
| The quick run | 1,818 | 1,739 | 1 each | 83,182; 11; 118; 1,270 | 594,642; 89 |
| `matching/` `pairs=all` | 37,021 | 36,716 | 1 each | 1,215,473; 13; 88; 989 | 3,165,828; 61 |
| `memory/` `pairs=all` | 93,641 | 92,957 | 1 each | 5,586,242; 7; 185; 2,653 | 19,548,917; 148 |
| `tokens/` `pairs=all` | 85,916 | 83,252 | 1 each | 4,468,131; 11; 136; 3,631 | 16,852,475; 121 |

No mark is taken up twice: a `Later` is spent when its walk is taken
up. A few marks are never taken up: their attempt was given up.

On the quick run the search asks 214,823 questions. The index reads
232,397 events to answer them, 14,479 of them again after a cut or an
end found late. 197,123 questions (92%) are asked where the engine does
not run today: 155,083 where an entry of the check is still open, so a
class may wait (`all_found`), and 167,471 inside an attempt.


| Move | What it changes | The number it moves | Size | Tests | What it leaves |
|---|---|---|---|---|---|
| 1. The certificate reads a part placed nowhere as empty | the line of section 1.A in `answers_due` | the 235 to 90 (measured) | 1 line, `replay.rs`; a sentence of the header of `paths/index.rs` | the 4 programs of A, `pairs=all`, 10 s; then `matching/`, `memory/`, `tokens/` `pairs=all`, 6 min | B and C |
| 2. Every question is checked | each answer of `path_spent`, `path_spent_before`, `path_spent_through_field`, `path_opened_into_names` and `path_bound_at` is left as `path_spent_for_choice` leaves its own; `certify` asks `spent_by` with `whole` and the tick of `before`, the opened slot, and the binder | questions no replay checks: 6 to 2 (`on_the_path` and `claim_on_the_path`, read through every `spent*`); the faults it finds: not known before it runs | about 150 lines in `paths/index.rs`, `replay.rs`, `replay/uses.rs` | `memory/`, `matching/`, `tokens/`, `loops/` `pairs=all` | the partings it finds; they wait for move 4 |
| 3. The cost of going back to a mark is counted | a count, no behaviour: how many times a part walked later is taken up, and how many events follow its mark in its statement, on the quick run | none; it decides move 4's driver | about 30 lines, taken off after | the quick run | |
| 4. One engine | the search's driver over `Paths` and `Uses` on a trail; the questions read the engine; `paths/index.rs` keeps the asking, the stamps and the answers | B and C, 90 to 0; the copies of where control gets 2 to 1; of spending 2 to 1 | `paths/index.rs` 1,355 to about 300 lines; `replay.rs` about 250 more, `replay/uses.rs` about 120 more (an undo for each change of `Paths` and `Uses`, some twenty kinds); about 700 lines fewer in all | `memory/`, `matching/`, `tokens/`, `loops/` `pairs=all`; the quick run, its instructions before and after | the three things the search's driver reads alone, held together by the certificate |
| 5. The live tokens are the count's | `live_held_of` reads the engine's live slots of `tracked` binders and their opened names; `named_field`, `read_through_names` and the `standing_for` and `local_value` tests go | readings of what is live outside the count: 1 to 0 (`unify.rs`); copies of four rules of the count in the checker 4 to 0 | about 170 lines out of `unify.rs`; the 18 callers keep their signatures | `loops/`, `memory/`, `tokens/` `pairs=all` | the decisions of the meetings and the loops, which the count judges |

Before move 4, B and C can be fixed in the index, C in some ten lines
(section 1.C). B would teach the per-record fold that a record ends with
a `match` the record it is placed in closes: a third copy of how the
replay reads a `match`. I would not write it. If move 4 waits, the 84
wait with it, in `failing.md`.

Move 4 could also not be taken, keeping the index and moves 1 and 2. Then
each new shape of the walk stays a possible fix of the index, as the 8
fixes and B and C were. Move 2 makes each such shape a fault the closing
run finds, not a wrong answer nobody sees.

## Account 2: every question checked

Branch `feat/every-question-certified` (`3b8a67f03`), not landed. Each
answer of `path_spent`, `path_spent_before`, `path_spent_through_field`,
`path_opened_into_names` and `path_bound_at` is left at its point, and
the replay reads it again there (`certify`): the slot through
`Uses::spent_by`, through a field or whole and of the uses before a
binding's tick; the part opened on the path (`Uses::opened_into`, with
the openings of a branch put aside where it ends); the binder.
`path_spent_before` takes the local whose binding bounds it, in place
of an `Order`, so the replay reads that local's tick.
`path_spent_for_choice` is `path_spent`.

On the quick run 43 programs part, in 532 answers. `path_spent` and
`path_opened_into_names` part nowhere.

| Question | Answers that part | Smallest program | What parts | Which reading is right |
|---|---|---|---|---|
| `path_spent_through_field`, the index says spent | 273 | `memory/cells_of_two_types_in_the_frame.lus`, 21 lines: LUS9003 at `(wide = 0, narrow = narrow)` | The access of a cell of the frame is a name bound inside a record opened into names (`Bind { inside: Some(_) }`), used in both rows. The index holds the name by its own class (`held_local`, `held_bound`), so each use spends it. The replay holds it as the subject it is bound in holds it (`subject_held`), and its uses fill no slot | The count's: how a name bound in a subject is held is its rule, and the index's is the copy of section 2, "How a local is held". Not proved by a fix |
| `path_spent_through_field`, the replay says spent | 241 | `concurrency/waits.lus`, 13 lines: LUS9003 at `loop forever unbounded { forever() }` | The loop's entry takes the record opened into names. The index, asked through a field, leaves out a use of the record itself. The replay fills the slots the entry takes | The count's, by its reading of the entry. Not traced further |
| `path_spent_before` | 10 | `library/stream.lus`, 477 lines; no smaller | The index orders a use and a binding by `Order`, numbers of the log moved to a mark; the replay by the ticks of its clock, in placement order. The index says a use stands before the binding where the replay reads it after | The count's: cause C, the order of placement |
| `path_bound_at` | 8 | `library/stream.lus` | The index says a local is bound once its binding is in the log. At the answer's point the replay has not read it: it is placed after the point | The count's: cause C |

One parting was the move's own: a local that bounds `path_spent_before`
and is bound after the point read as "came in before the log". Fixed on
the branch: every use on the path then stands before it.

All four are copies in the index of a rule of the count. One engine
removes them with B and C. Unchecked questions stay 6 on `main`; 2 on
the branch (`on_the_path`, `claim_on_the_path`). The move lands after
Account 4.

## Account 4, sized

### The four readings

**`Paths`, and every kind of change of it and of `Uses`.** The table
below. Of the changes, a stack (positions, entered, statements in
front, functions, closures, matches, the branches of `Uses`) is undone
by putting back what was popped. A table that only grows (binders,
`of_local`, `begun`, `never_ending`, the slots, `taken`, `opened`) is
undone by cutting it back. A value overwritten (`constant`, a subject's
holding, a slot filled or emptied, a slot's stamp) is undone by putting
back the old value. Only `Skeleton` has an undo today (`Undone`). `Uses`
keeps a trail per `match`, but to join the rows, not to take a reading
back.

**How the walk opens and places a record** (`log/writes.rs`,
`log/rules.rs`, `log/kept.rs`; `luminus_rules_typing`
`kernel/steps/brackets.rs`; `luminus_checker_tokens` `waits/waiting.rs`):

- A part walked later (`Check::later`, made by `postponed` before the
  place is reserved): `count_stood` opens a record and places it at once,
  a `Part` at the mark in the record being written. Its events come when
  the walk is taken up (`resumed`, `count_resumes`), into that record.
  It is placed before its events exist.
- A part walked where its rule asks (`Check::part`, `apart_begins`): a
  record of its own, placed by the rule that takes it (`place`), early
  (`place_early`), or nowhere (`placed_nowhere`). It exists before it is
  placed.
- A question the search walks aside (`Check::aside`): a record placed
  nowhere.
- A statement in front (`Check::in_front`, `front_begins`): no record.
  `Front { began }` and `EndFront` in the record being written. The
  replay sets aside the positions entered since the statement began.

The engine reads only placed records, and stops at the end of one still
open (`run_engine`). So it never reads a part before its rule takes it,
and it reads a part walked later only once the walk has ended.

**The other analyses.** None changes `Paths`: each hook is given
`&Paths` (`each!`, `each_checked!`). `Paths` reads none of them: the
only reads of an analysis in `replay.rs` are `closed.visits` and
`uses.spent_by` in `certify`. `Paths` and `Uses` can run alone.

But `Paths` and `Uses` ask the class of each position they enter
(`enter_held_at`, `enter_constant_at`, `held_at`, `subject_at`,
`subject_held`) and each binder they hold (`held_through` in `used`).
Where a class waits, the step stops (`Refusal::Stuck`), and that is why
the engine runs only once every entry is found. The index asks a class
only for the local a question names, when it is asked (`held_local`).
155,083 of the quick run's 214,823 questions (72%) come where an entry
is still open (move 3).

**The empty `match` of B.** It is written by the search's contradiction
(`luminus_checker_tokens`, `search/contradiction.rs`,
`refuted_in_front`): a statement of `Empty` bound in front of
`(got = 0)`, then a `match` on it with no row. Its proof is a tuple of
three whose last field reads `held`. The two calls of `meeting_where`
relate nothing, so the rows do not contradict each other. Whether
`Access(at, value, part = _)` with `part` left open contradicts by
itself I did not settle, so it is not in `failing.md`. B's fold is wrong
either way.

### Every change of `Paths` and `Uses`, and its undo

| Field | Change | Undo | Undo today |
|---|---|---|---|
| `Paths::positions` (`here.rs`) | `enter`, `enter_erased`, `enter_type`, `leave`, `set_aside`, `enter_again`, `function_begins`/`ends`, `lambda_opens`/`ends`, `stood`, `resume`, `restart` | the inverse, with what `leave` and `function_ends` popped | none; `Positions` is `Clone`, the depth of the walk |
| `Paths::entered` | push, pop | pop, push back | none |
| `Paths::fronts` | push, pop | pop, push back | none |
| `Paths::begun` | insert | remove | none |
| `Paths::binders`, `of_local` | push and insert, never removed | truncate, remove | none |
| `Paths::functions`, `closures` | push, pop | pop, push back | none |
| `Paths::matches`, `match_number` | push, pop; the number up | pop, push back; the number down | none |
| `Paths::taken_apart` | push, pop | pop, push back | none |
| `Paths::reach` (`Skeleton`) | `step` | `undo(Undone)` | yes |
| `Paths::ending` | push, pop | pop, push back | none |
| `Paths::never_ending` | insert | remove | none |
| `Paths::constant` | set, cleared, given back | the old value | none |
| `Paths::subjects` | insert, then overwritten (`subject_held`) | the old value | none |
| `Paths::event` | set | the old value | none |
| `Uses::nodes` | a node made (`node`, `part`): a child linked to its parent | unlink, truncate | none |
| `Uses::nodes`, a slot | `fill` (`used`, `used_event`, `used_at`); emptied at a row's end; `stamp`, `agree`, `joined` at a row's end, given back at the `match`'s end | the old values | the rows' join only (`touched`) |
| `Uses::slots` | push | truncate | none |
| `Uses::trail` | push, `split_off` | the reverse | none |
| `Uses::bound` | push, truncated at a scope's end (`close`) | truncate, push back | none |
| `Uses::taken`, `opened` | insert | remove | none |
| `Uses::branches`, `functions` | push, pop | pop, push back | none |
| `Uses::clock` | up | down | none |

That is 22 kinds, one undo each. All are O(1) but a pop that carries a
vector (`fronts`, `branches.touched`), which costs what it carries.

### The driver

From move 3: each mark is taken up once. When it is, a median of 7 to
13 events follow its mark, and 83,182 in all on the quick run.

- **Going back on the trail.** At a take-up, the driver undoes the
  changes of the events after the mark, reads the walk's events into the
  record placed there, and reads the events after the mark again. Cost:
  twice the events after the mark, 166,364 on the quick run (2.4M, 11.2M
  and 8.9M on `matching/`, `memory/`, `tokens/` under `pairs=all`).
  Bytes: one trail entry for each change past the last finished
  statement, of some 16 to 40 bytes, as the index's `(u32, Undo)` now.
- **Keeping the state at each mark.** A copy of `Paths` and `Uses` at
  each mark. Their size follows what came before the mark: 594,642
  events before the 1,818 marks of the quick run, against 83,182 after.
  The events after the mark must still be read again, since the walk's
  uses stand before them. So it saves the undo and copies some seven
  times as much.

The driver goes back on the trail.

**Against the index.** The index reads 232,397 events on the quick run,
each once and 14,479 again. One engine reads them and 166,364 more:
about 1.7 times. Its question walks the slot tree under the path in
place of a scan of the local's uses (not counted). So one engine costs
more than the index in events read.

**One engine is not possible as section 4 wrote it.** The search asks
72% of its questions where an entry is open, and `Paths` and `Uses` stop
at a class that waits. One engine needs, first, that they ask a class
where a use or an end judges it, not where a position is entered. That
changes the final run too. Without it the search's driver stops at the
first class that waits, and something past it answers the questions:
two readings again.

### Account 4.1: where the classes are read

The hypothesis was that `Paths` and `Uses` could keep the type and the
mark of what they enter, and ask the class where a use reads it. What
was read decides against it.

**Each class `Paths` and `Uses` read, and who first needs it:**

| Where it is asked | What it decides | Who first reads the answer | Can it move |
|---|---|---|---|
| `enter_held_at` (`held_standing`), and the walk's own `enter_held` | whether the position is entered erased (`None`), and its `At` | every event inside: `here().erased()` makes a binding `ghost`, drops a use, erases what is entered below | no: it decides which positions are entered |
| `enter_constant_at` (`computes_of`) | whether a constant is computed or erased (`At::Unheld`), and the standing of what the checker computes (`Paths::constant`) | the next use (`before_constant`), at once | no: it changes `Paths` at the entry |
| `EnterResult` (`held_at`) | the result's `At`; `result_entered` | the analyses at the entry itself, and `flow` of the next entry | no |
| `Function` (`kind_value`) | whether the body is erased | every event of the body | no |
| `Bind` (`binding_ends`) | whether the path ends there (`Skeleton`, `Paths::ending`) | the next event: `never_returns` | no: the index's `unsure` |
| `Bind` (`held`, `held_bound`) | `Binder::held` | its uses (`held_through`) and its scope's end (`close`) | yes |
| `subject_held`, at the subject's `Leave` | how the names bound inside are held | the `Bind` of each name | yes |
| `subject_at`, a callee | `At::Unheld` or `At::Callee` | its use, the next event | yes |
| `Uses::used` (`held_through`) | whether a use fills its slot | the use itself | it is already where the use reads it |

**Where a class's refusal is said, and in which order.** The walk asks
each entry's class as it enters it (`log/rules.rs`, `enter_held`). It
refuses at once what a known class refuses, and where the class waits it
logs the position as counted and held alone. The replay asks again,
event by event in placement order, and stops at the first refusal: a
`Wrong` ends the run at the event's place (`Replay::blamed`); a class
that still waits is the fault `Waits` there (`run_engine`). Moving the
three reads that can move would move such a refusal from the binding to
the first use or the scope's end, and with it its line.

**The sources.** rustc runs the borrow check on MIR built after type
inference (`rustc_borrowck`, `mir_borrowck` over `mir_promoted`;
`rustc-dev-guide`, `borrow-check.md`). Whether a value is copied or
moved is known from its type before any check of resources begins, and
nothing is deferred. The Iris proof mode fixes a hypothesis as
persistent or spatial when it is introduced (`envs` has the two
contexts `Γp` and `Γs`). It solves the ground classes of a term before a
tactic and the rest after its unification. It never closes a goal with a
hypothesis or a goal that is an evar (`ltac_tactics.v`, the note on type
class search; `iAssumption`; the `is_evar` guards). Both decide the class
of a resource where it comes in, and wait for it, not for a use.

**The count** (`one_account/account41.patch`, `account41.py`; the
quick run on `147107558`): of the 145,140 questions the search asks
where an entry is open, 105,250 (73%) meet, past the last statement the
engine finished, a class that waits in a read that cannot move. 14,256
meet one in a read that could move, and none of them meets only those.
Moving the three reads frees no question. Past the last finished
statement lie a median of 193 events, 11,684 at most.

**What the search's driver would answer there.** At an entry whose class
waits, it can only take the walk's choice: the position counted, held
alone, its class asked again at the replay. That is what the index reads
now, and the final run may read it otherwise, which the certificate
says. It is the index's `unsure` made general: three questions in four
would rest on it. 4.1 lands no code, and 4.2, whose undos serve 4.3's
driver alone, waits on the decision this number asks for.

### Account 4.2: what the search's driver reads where a class waits

The final run asks each class where a resource comes in, as rustc and
Iris do. Where a class still waits, the search's driver reads what the
walk logged at that entry, and the final run judges. The walk asks the
same classes as it enters (`log/rules.rs`, `enter_held`, read whole).
Where one waits, it holds what it enters counted and alone, and leaves
the class to the replay.

| The read | What the walk logs where the class waits | What the search's driver reads | How it goes back |
|---|---|---|---|
| A position's erasure (`enter_held`, `held_standing`) | `EnterHeld`, counted: the class around read as `linear` (`enclosing`), the position `Standing::Held` with `inside` from that | the position entered, `At::Once { tracked }` as the walk's `in_tracked` says: held alone | the first such entry is kept, as `unsure` is; its class is asked again at each question; once known, the trail is undone to it and the log read again from it |
| What a constant computes (`enter_constant`, `computes_of`) | `EnterConstant` with the `computes` the rule gave (`unwrap_or(computes)`): `WhereFree` stays, so the constant is computed | a constant computed, `Paths::constant` set | as above: `WhereFree` may come out `Never` (`At::Unheld`, no constant) |
| How a result is held (`enter_result`, `held_at`) | `EnterResult`, and a standing of the result; the walk asks no class here | no choice of the walk: the driver reads it held alone, `At::Result` | as above; the cost is one more entry kept, read again where it comes out `ghost` or `tracked` |
| A function's kind (`function_begins`, `kind_value`) | `Function { kind: Waits }`; `Positions::function_begins` sets aside the erased positions around, as for a tracked function | the body counted, as the walk counted it | as above: a kind that comes out `Erased`, or not `Tracked` where the walk stood erased, erases the body |
| Whether a binding ends its path (`binding_ends`) | `Bind`; the walk asks nothing here | no choice of the walk: the driver reads it as not ending, as the index's `unsure` does | what `unsure` does today: `binding_ends_logged` asked again at each reading, and the log read again from it once known |

**How it learns that a class came out.** The index learns by asking
again: each reading asks `binding_ends_logged` of the first unsure
binding, one class question per question, and reads the log again from
it once it is known (`read_log`). The driver does the same for the
first entry of the five whose class waited. The others behind it are
asked again as the read goes on past it. That costs one class question
a question, and the events from that entry read again once each time a
class comes out.

Two of the five have no choice of the walk to read, the result and the
end of a binding. There the driver reads what the walk did not
contradict: held alone, not ending. What they cost is that of the
other three: one entry kept, and a reading again from it.

### Account 4.4: the search's driver, counted beside the index

The driver is on the branch `feat/search-driver-beside-index`, not
landed (`replay/search.rs`, about 600 lines, and about 530 changed in
`paths/index.rs`, `replay.rs`, `replay/uses.rs` and `log/kept.rs`). It
reads the engine in placement order onto the trail. At a question it
goes back to the first step that no longer stands: a cut, a take-up, a
subject said since, a record placed early that was placed since, or the
class that waited and came out. It reads a record not placed yet at the
end of the record it was opened in. It answers each question the index
answers, and the index's answer is the one used. Under `ONE_ACCOUNT_44`
each question and each answer the final count checks prints a line, and
`one_account/account44.py` counts them.

The driver reads under the refinements in force where the walk stands,
and puts none of a branch in force. Ending a refinement and putting it
in force again changed two verdicts (`library/arc.lus`,
`tokens/match_address.lus`) with no event read between. A memo dropped
at the end is read as more than a memo (`failing.md`, A refinement ended
and put in force again). A class read inside a branch is then read
without that branch's facts.

| Count | The quick run (876 programs, 0 failed) | The 15 programs, each alone under `pairs=all` (2,209 checks, 90 failed, as without it) |
|---|---|---|
| Questions | 212,957 | 3,074,069 |
| 1. The driver and the index differ | 600 (field 524, before 76); the driver does not stand there in 4,823 more | 8,387 (field 7,706, spent 681); 0 not stood |
| 2. The index parts from the final count | 532 (Account 2's), of which the driver parts in 8 and is right in 524 | 8,290 (654 choices, the 90 checks; 7,636 others), the driver right in all |
| 3. The driver parts from the final count | 2,180: 2,172 where it does not reach the point, as the part is placed elsewhere; 8 where a class the walk chose came out otherwise (a binding's end; the index parts there too); 0 by a cut | 0 |
| 4. The events read | the driver 396,874, the index 232,596 | the driver 9,305,279, the index 3,892,053 |

The quick run's instructions: 1,403.43 G with the account off. With
the driver's answers used (`ONE_ACCOUNT_44=alone`, the index still asked
beside it and every line printed), 2,055.13 G, and `loops/written_cell.lus`
fails (LUS2001 at `again()`). There the driver and the index differ in
90 `before` answers that the final count checks in none: the slot spent
after a binding the driver has not read reads every use.

What 4.5 needs first: the 2,172 answers the driver does not reach, read
where the final run places the part; the answers to `before` checked,
the reason of `written_cell`; and the cost, which reads 1.7 to 2.4 times
the index's events and is not yet less than the index's.

### Account 4.5: the driver at every point, checked, and its cost

On the branch `feat/search-driver-beside-index`, five commits after
4.4's. What was read first, in each part:

**The points it did not reach.** The 4,823 questions and the 2,172
answers were all asked at the end of a record being written, inside a
part walked apart. None was a part placed elsewhere. They had two
kinds:

| Kind | Questions | What the final run does there |
|---|---|---|
| A class waits at a scope's end (`close`, `whole_by_fields` in `replay/uses.rs`), and the driver stopped | 4,147 at an `EndBranch`, 12 at an `EndFunction` | reads on: the class is decided once the part is taken |
| A record taken back and made again under the same number, and the driver read the old one (`examples/lanes.lus`) | 664 | reads the new one |

The first now reads on and keeps the class as one that waited
(`Waited::Unknown`), asked again where the walk decides it. The second
reads a stamp on each record (`Record.made`), never given twice: a
record with another stamp is read again. The final run confirms the
driver's answers of both kinds, so neither is a finding.

**Every answer checked.** The final count checks the driver's answer
to `path_spent_before`, `path_spent_through_field`,
`path_opened_into_names` and `path_bound_at` where the index's is
checked. `on_the_path` and its claim stay unchecked: they choose which
paths the walk tries, and say nothing the final count reads.

`loops/written_cell.lus`, the 90 `before` answers: the index is right.
`access` is used at line 13, `mutable a.dereference = i`, in the second
branch of the `else` (event 107). The token the loop binds for the
next turn comes after (event 139). The driver read the use as made at
the join of the two branches: `branches_end` filled the slot with the
join's time (`fill`, `replay/uses.rs`). That was a defect of the uses'
clock, and the final count had it too. A use joined at the end of a
`match` now keeps the time of the last branch that used it
(`joined_at`). The binding's question read the walk's last event in
place of its own; it now reads its own (`walked_apart` from `bound`,
`tokens/stream.lus`).

**The cost counted alone.** `ONE_ACCOUNT_44=alone`: every question
reads the driver, the index answers none (0 times on the quick run),
and nothing prints. 1,859.50 G, against 1,404.08 G with the account
off. Where it went, on the quick run's 212,957 questions:

| Work | Count |
|---|---|
| Events read | 394,409: about 190,000 once, 204,400 again after going back |
| Going back, by cause (times; events read again) | take-up 4,431, 130,935; subject 1,000, 41,664; end of writing 198,210, 21,248; before a part about 847, 7,900; waited 124, 1,793; placed 92, 863; cut 0 |
| Records looked at for those placed nowhere yet | 2,274,810,113, about 10,700 a question, to find 3.5 |

Running that look twice cost 323 G more, so it was 323 G of the 456 G.
The structure: the driver keeps only the records it reads. A record
comes onto the list where it is made, gets its first event or is
written again, and leaves where it is said or left empty. A cut looks
at all of them again. 65 lines added, 36 removed. It looks at 7.0 M
records in all, 33 a question. The quick run alone is now 1,405.56 G:
+0.11% against the account off, +0.15% against 4.4's 1,403.43 G. The
events read again are about half of those read, and they cost at most
the 1.49 G the driver alone costs over the index. Reading them once is
not worth a structure.

| End | Before | After |
|---|---|---|
| The driver parts from the final count | 2,180 | 0 |
| Questions where it does not stand | 4,823 | 0 |
| Programs that change what they say with its answers used | 1 | 0 |
| Questions no replay checks | 6 | 2 |
| The quick run's instructions, the driver alone, against `main` | +32.5% | +0.15% |

The index still parts in 514 answers (all `field`), and the driver is
right in all 514. `memory/fields.lus` and
`tokens/an_address_fixed_later.lus`, under `pairs=all` with the driver
alone, fail 0 checks (6 each without it).

### Account 4.6: the questions read the driver, and the index goes

The search's questions are answered by the driver alone
(`paths/questions.rs`, 331 lines, in place of `paths/index.rs`, 1,613).
What stays of the index is the answers it keeps for the replay to check.
Each is taken back where a cut takes the event it was given after, by
its stamp. The driver answers every question, where it stops short too,
as it stands. It hands back the question with its answer, so the replay
asks the same question again. Every answer of what was spent, opened
into names or bound is checked; whether an event stands on the path is
not. The account's lines and `ONE_ACCOUNT_44` go. The commit:
18 files, 474 lines added, 2,189 removed.

`pairs.sh` on the three folders then failed 78 new meetings, in four
programs. In each the index answered right and the driver wrong, on a
rewrite the quick run does not make. Two causes, both of the driver,
each fixed:

| Cause | Programs | Fix |
|---|---|---|
| A record walked where its rule asked it, not placed yet, was read at the end of the record it was opened inside as that record is now. The engine places it early, after the event that was last when it opened. A `match` the moves put in front begins in it and ends in that record after it, so the driver read the `match`'s end before its beginning, and ended the outer branch in its place. | `tokens/frozen_by_the_program` 38, `tokens/meetings` 8 | each record keeps that event (`Record.after`), and the driver reads the record after it |
| The driver reads under the walk's refinements. A local a `match` read later refines was read as its fields before that `match` too, so a use of it filled nothing. | `matching/scrutinee_a_statement` 23, `tokens/tracked_binder_with_open_arguments` 9 | a local is read as refined past the `Refine` the driver read, and to the end of its branch (`Paths::refined_read`) |

167 lines added, 51 removed. The smallest programs are `frozen` and
`scrutinee_a_statement` rewritten, a `match` of two rows of ten lines
each. After the fixes, `pairs.sh`: `matching/` the same 0, `tokens/`
8 (38), `memory/` 54 (120). The 96 that left are the 90 of the 15
programs and `memory/binders.lus` (6, LUS4001), and none came.

The whole run then failed one meeting, `loops/written_cell.lus`
rewritten with `reduce-binding-else`, LUS2001 at `again()`. The
loop's head asks, at the loop's end, whether `access` was spent before
the token the write binds in the `.Yes` row. A use every row made
kept the time of the last row's use (`joined_at`, Account 4.5), here
the `.No` row's, after that binding. In the program as written the
binding is in the last row, so 4.5 did not show it. A joined use now
keeps the time of the first row's use, the earliest. That only turns
"not spent before" into "spent before", so it never makes two tokens
in hand together. The rules' look reads no binding of a row past a
`match` of two rows or more, so its verdicts do not move. 7 lines.

Then the whole run: 878 programs, 0 failed; 2,290 meeting checks, 0
failed. `pairs.sh` the same as above. The quick run: 1,406.81 G
(+0.19% against the account off before the rebase, which brought two
programs).

### Account 5: the live tokens are the count's

**What was read.** `live_held_of` (`unify.rs`) takes the tokens of the
scope by their head that stand, and keeps each that four rules and
three questions of the driver leave. The rules, each beside the rule
of the count it copies:

| The list's rule | The count's | Where they part |
|---|---|---|
| `standing_for`: a local a loop's binder stands for is left out | `JoinCaptured`: a value held once, bound around the innermost join point, is read only as it is given | a token from around a join point that no binder stands for: the list offers it, and the count refuses its use |
| `named_field`: a field of a local whose value is a record of locals is the local the value names | a name a pattern binds is the field's own slot (`Uses::bind`, `part`) | a record built from locals, `x = (a, t)`: the build spends `t`, and the list loses the token `x.1` holds |
| `read_through_names`: a field under a record opened into names is no token of its own | the children of an opened slot are its names (`opened_on_path`) | none found |
| `live_tokens` skips a local with a value | the local's slot | a local bound to a value that holds its token |

The 13 calls in 10 files are reads at one point but three, which keep
a copy: a loop's carried tokens (`handed_locals`, at its entry), a
meeting's `starts` (where its paths begin) and its `crossing` (fixed
at its first end). Each is stale where a part walked later places a
use before its point, as moves put in front. Then the loop's entry,
the meeting's logs and the answers of later ends read it. Counted
(5.3): read again at its point, each copy was the same at all 5,281
reads of the quick run and of the five programs below. What crosses
is made after the press, where no request on the path waits; a label
copies no token. A claim outstanding across the point of the starts or
of a join's carried tokens is the case left (`failing.md`). `search/request.rs` (`sorted`) is a second copy of
the list's reading, with where each spent token went, and
`token_facts.rs` (`held`) a third, narrower one.

**What the sources do.** All three were read in `reference/repos`. In
each, what is live is the state where the search stands, threaded
through it, not a list made again from the scope and asked of.
- The Iris proof mode's `envs` (`proofmode/environments.v`) is the
  spatial context of the goal. A tactic reads it and `envs_delete`
  takes out what it uses.
- Silicon's `consume` (`rules/ChunkSupporter.scala`) takes the heap
  `h` and gives the heap left.
- VeriFast's `consume_chunk_core` (`assertions.ml`) walks the heap's
  chunk list and goes on with the list without the chunk.

**The count beside** (`feat/live-tokens-beside`, not landed). The
driver says what each token's slot is where the search stands
(`Slotted`: live, spent, captured, opened, through names, named,
free). On the quick run (880, 0 failed), 12,265 asks, 297 where the
two lists differ: 485 tokens the list reads as named, which the
driver holds live, and 149 the list holds live, which the driver
reads as captured. Each program alone, as written: 912 named, 287
captured, 1 free (`constants/keys_errors.lus`), and 39 locals with a
value that `live_tokens` skips while the driver holds them live. The
smallest programs:
- named: `termination/measure_with_a_part_left_out.lus`;
- captured: `concurrency/kept_part.lus` and the library's own code;
- with a value: `loops/trace_after_a_call.lus`.

In every named difference the local the value names is spent. The
programs of `pairs/tokens.txt` and `pairs/memory.txt`, each alone
under `pairs=all`:

| Program | Asks | Differ | Captured | Named |
|---|---|---|---|---|
| `memory/array_cut.lus` | 12,746 | 2,015 | 3 | 2,020 |
| `memory/mend_named_by_a_field.lus` | 2,940 | 163 | 3 | 168 |
| `memory/mend_of_a_range_moved_into_a_larger_block.lus` | 2,369 | 204 | 3 | 209 |
| `memory/range_after_the_first_cell_of_a_token.lus` | 2,779 | 7 | 3 | 12 |
| `tokens/a_written_entry_reads_a_binder_a_token_fixes.lus` | 2,369 | 204 | 3 | 209 |

Their failures are the 62 of the files.

**Which is right.** Every difference is the list's own defect:
- **Captured**: a token the list offers there is one the count refuses
  to let any use take.
- **Named**: the text names it a candidate (`language/tokens.md`,
  Candidates: "the `tracked` fields that opening lets out ... of a
  local that holds a record, at any depth"). The list hides every field
  of a record built from locals.

A token around a lambda is apart from both: the lambda's environment
reads it where the search offers it there (`environment.rs`). So the
driver says so (`AroundLambda`), and it stays in hand.

**The move** (`feat/live-tokens-from-the-count`, not landed). The list
keeps the tokens the driver holds in hand. The four rules go from
`unify.rs`. `sorted` reads the same verdict, with where a spent token
went, and `token_facts.rs` reads `ThroughNames`. 9 files, about 210
lines added, 175 removed. The quick run: 880 programs, 2 failed, and
1,405.73 G (-0.08% against 4.6's 1,406.81 G on 878). The two that fail
are two rules the hiding of named fields stood in for:
- `memory/an_access_does_not_leave.lus` says LUS4001 where LUS4018 is
  marked. The block's value, `(p = x.pointer, h = _)`, is named before
  the scope closes, and its field `h` holds the cell's access. The
  cell's end, found by the search, takes the access out of the value.
  The text says the cell ends before the value is given (`memory.md`,
  A local with an address), so what a path gives is no candidate of
  the searches its close makes. That rule belongs where the path
  closes (`path_end.rs`, `closed`), with a setting the search's split
  and the list read. It is about 40 lines, in `luminus_checker_state`
  and `luminus_checker`.
- `examples/mutex_counter.lus` says LUS4001 at line 108. The left-out
  `stake` and `seen` of `for_second` now find the fields of
  `for_first`, which the text names candidates, and the search takes
  them. Then `state = for_first` uses it again. By the text the program
  as written is refused, or the text means a record built and named to
  be given is no candidate. That is the owner's to decide, before the
  list can be the count's.

**Landed.** Five commits on `main`, in order:
- **The search's split.** The search joined held pieces that each held
  the part asked. The text makes each an answer (What a request takes;
  The search: "several answer: LUS4020"), so now each answers alone,
  and pieces are joined only where none does
  (`two_pieces_that_each_answer.lus`). Where the scope contradicts,
  every piece proves below, and the contradiction answers (Where the
  hypotheses contradict). The mend's field reads that answer as a
  token: `pairs.sh` found 14 meetings that said LUS4020 or LUS4018.
- **5.1.** What a path gives is a setting for the extent of its close
  (`Giving`). The list and the search's sort skip it.
- **The move**, with 5.2. By the text, `mutex_counter` at line 107 has
  two candidates for `for_second`'s `stake` and `seen`: the halves left
  with no name, and `for_first`'s fields. So it is LUS4020, where the
  compiler had joined the pieces (LUS4001 at line 108). The example now
  starts the first thread before it builds the second state.
  `a_field_of_a_record_answers.lus` shows three ways: both built with
  the fields found (LUS4020), both built with each half named by
  `split_stake` (accepted), and in turn (accepted).
- **The copies' reasons** (5.3, above).

`pairs.sh` found two defects of the driver's verdict in 152
meetings of `tokens/`, fixed in the move:
- A token bound around a loop and read by a lambda inside it was read
  as around the lambda, beside the loop's binder that stands for it.
  A token is around a lambda only where every function between is a
  lambda.
- A field named in a branch that had ended was still named in the next
  branch. Every binder is now kept in a scope list that a branch or a
  function closes, and only those name a slot.

The move deletes the questions nobody asked once the list read
`Slotted`: `spent_through_field`, `opened_into_names` and the driver's
`Opened` question. The answers kept for the replay are plain data
(`paths/answers.rs`), and `Slotted` is the uses' own
(`replay/uses.rs`). Nothing in the crate's cycle names
`paths/questions.rs` now, so the cycle is 26 modules again.

### The commits, in order

Each leaves `main` passing (the quick run, `pairs.sh` on the folders
the commit reaches):

1. `refactor(count): a position asks its class where a use reads it`.
   `Paths` and `Uses` keep the type and the mark of what they enter, and
   ask the class where a use, a leave or an end reads it. The final
   driver's answers do not change. Its instructions stay within 1% on the
   quick run. About 200 lines, `replay.rs`, `replay/uses.rs`. The risk:
   where and in which order a class's refusal is said.
2. `refactor(count): an undo for each change of the paths and the uses`.
   The table above. The final driver drops each undo, as it drops
   `Skeleton`'s. About 250 lines. No behaviour changes.
3. `feat(count): the search reads the engine`. The search's driver reads
   on from the engine, in placement order, onto the trail. It goes back
   at a take-up, and reads a record not placed yet at the end of the
   record it was opened in. A cut undoes. A class that waits reads as
   `unsure` does. The questions read the engine, and `paths/index.rs`
   keeps the asking, the stamps and the answers. B and C, 90 to 0. About
   400 lines.
4. `refactor(count): the index's own reading goes`: the uses list,
   `inside`, `fields_of`, the per-record fold, the dead ranges, `settle`,
   `stands_for_later`, `open_at_later`. About 1,000 lines fewer.
5. Account 2 lands, rebased: unchecked questions 6 to 2. Its 532
   partings are copies 3 and 4 remove.

## 5. What I did not read, and what could make this wrong

- B and C were found in 18 of the 90 by reading traces, and given to the
  other 72 by their mark in the trace. No fix of B or C was run, so the
  84 and 6 are not proved by a fix as the 145 are. Account 2's
  partings are judged the same way.
- Whether `Access(at, value, part = _)` with `part` open is a type of no
  value, which would make the contradiction of B's empty `match` right.
- How many of the questions asked where an entry is open meet a class
  that waits in `Paths` or `Uses`: move 3 counts the open entries, not
  the classes the engine would ask.
- `unsure`: move 4 keeps the index's way, reading a binding whose class
  waits as one that does not end its path. Making the search wait there
  in its place may change what programs say. I did not try it.
- Papers: I found none on checking linear or separation-logic resources
  incrementally during proof search beside a checker of the finished
  derivation. The Iris proof mode is the nearest. Celf and Lolli I only
  recall: one context, in derivation order, like Cervesato.
- The language text on what a part placed nowhere counts: I read
  `record_counted` and the count's header, and no passage of `language/`
  says it in those words.
