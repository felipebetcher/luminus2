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

Yes, as one engine with two drivers. The engine is the replay's `Paths`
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

## 5. What I did not read, and what could make this wrong

- The empty `match` in the `.There { (got = 0) }` row of B's program: a
  `match` on a value of a type of no constructor, in a row that should
  return. Both readings take it as written. If the walk should not write
  it, B's trigger is a defect of its own, and the per-record fold is
  still wrong for a `match` in front across records. I did not find
  what writes it.
- B and C were found in 18 of the 90 by reading traces, and given to the
  other 72 by their mark in the trace. No fix of B or C was run, so the
  84 and 6 are not proved by a fix as the 145 are.
- `log.rs` and `log/` (writes, rules, counting, kept), read only where
  the index reads them. How the walk opens and places a record of a part
  walked later, and of a statement in front, I took from the traces, not
  from `luminus_checker_tokens` (`waits/waiting.rs`, `search/stage.rs`).
- The other analyses of the replay (`closed.rs`, `runs.rs`, `region.rs`,
  `compiled.rs`, `captured.rs`): move 4 runs `Paths` and `Uses` alone in
  the search's driver, and assumes the others need not run there. Where
  `Paths` reads what another analysis computed, that is wrong.
- Whether `Paths` and `Uses` can be undone change by change. `Uses`
  already keeps a trail per `match`, and `Skeleton` gives back an undo
  for each step. The rest of `Paths` (the positions of `here.rs`, the
  statements in front, the subjects held) I did not read for it.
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
