# What no type refuses yet

Read on `refactor/order` after Left 3, 8 December. No code changed. Five
kinds of defect pass the types, the tidy and the nets today. For each:
the defect, what the sources do, whether a type, the tidy or a net can
refuse it, and the move with its size or the reason no structure refuses
it. A source marked "read" was read for this; "recalled" was not.

## Bottom line

| | Defect | Refused by | Move | Size |
|---|---|---|---|---|
| 1 | a step on a kind, not read where a definition ends | a net: `woken_left` reads a kind that stands final | the rules answer whether a kind is final; `woken_left` keeps a step on a final kind | about +25 lines, 3 files |
| 2 | the 8 claims that the way taken waits too | a net: each claim is a promise checked where the statement ends | `read_again_by` records the unknown; an open promise with no step made on it since is a fault | about +60 −10 lines, 10 files |
| 3 | a count compared by its written form (`cut_by`, rows 55 and 60) | no type; the text decides it | a cover that arithmetic proves cuts at the count asked, as one not proved does | about +5 −8 lines, 1 file; to check on 806 |
| 4 | the 104 readers that may say "no" of an unknown | a count, through the one door they share | a probe at `Value::as_it_stands` and `without_a_wait` sorts the 104 by reach on the quick run | probe about +25 lines, not landed |
| 5 | the walk read in another sequence than the text | no structure in the walk; a net on events | a table of the events of 6 forms in the text's order, read by a net and not by the walk | about +150 lines; catches the shape of 8 of the 9 |

## 1. A step on a kind, not read where a definition ends

**The defect.** Where a definition ends, `woken_left`
(`luminus_checker_state`, `unknowns.rs`) finds a step that was woken and
not taken up, or that is on the list of an unknown given its value. It
skips the entries of a kind (`waiting_since` filters `Purpose::Kind`).
A kind may stand at its least so far, which is no answer, and what reads
it is owed to the end of the block (`kinds.rs`, `kind_owed`). So a wake
lost on a kind that is final is not found. No program shows it yet
(`failing.md`). It is the gap Left 2 left at the definition's end.

**The sources.** Lean ends elaboration with
`processPostponedUniverseConstraints`, which runs the postponed level
problems with `mayPostpone := false` and throws
`throwStuckAtUniverseCnstr` for what is left (`Elab/SyntheticMVars.lean`,
read). Agda reports each constraint still unsolved where a declaration
ends (recalled). Both tell what is left from what is still open by a
state the solver holds, not by the driver's guess.

**What refuses it.** A type cannot: "lost" is a fact about the run. A
net can, and the rules already hold the state it needs:
`kind_standing(unknown)` answers `Standing::Final` or `Standing::Least`
(`luminus_rules_conversion`, `types/kinds.rs`). `luminus_rules` does not
re-export it to a driver, and the use count reads it
(`log/rules.rs`, `kind_value`).

**The move.** One question on the rules' door, "whether this kind is
final", and `woken_left` keeps a step on a kind entry whose kind stands
final, as it keeps one on a value given its value. A kind at its least
stays out, owed to the block's end. About +25 lines in `kinds.rs`, the
door of `luminus_rules` and `unknowns.rs`.

## 2. The 8 claims that the way taken waits too

**The defect.** `Waited::read_again_by(Reader)` answers none for a wait,
on the claim that the way taken reads the same unknown again and waits
there. `waited.rs` says "Nothing checks that it does". The 8 places:
`unify.rs` (`deeper_solved`, `answered_by_search`), `place.rs`
(`holds_address`), `decision.rs` (the meeting's result), `call.rs`
(`asked_empty`), `in_front.rs` (the probe of a refutation), `search.rs`
(`answered_by_one`) and `stages.rs` (the class of a value stage). A
claim that is false is the shape of the 8 waits no keeper held
(`designs/waits.md`, Bottom line): a probe asked first, the rule read
past it, and the wait was lost.

**The sources.** Agda reads past a `Blocked` value only through the
field `ignoreBlocking`, named and unchecked
(`Syntax/Internal/Blockers.hs`, read). Lean's `postponeIsLevelDefEq`
keeps the problem itself and re-runs it (recalled). Neither checks a
promise made by a reader that let go of its wait.

**What refuses it.** A type cannot: the claim is about what a later
step does. A net can, cheaply, since every claim names its unknown. The
waits of one statement are on the lists of `Unknowns`, and each step has
a number.

**The move.** `read_again_by` takes the checker and records the
promise: the unknown, the number of steps so far, the place and the
`Reader`. Where the statement ends, before `woken_left`, a promise whose
unknown is still open and has no step on its list made since is a
fault at the promise's place, LUS9003. A solved unknown keeps its
promise. About +60 −10 lines: the trait method and its 8 callers,
`Unknowns` and the check at the end. The net runs in every run; each
run of the programs then checks the 8.

## 3. A count compared by its written form

**The defect.** `library/array_list.lus` 806, under `FirstFirst` and
`AtStatementEnd` before Order 8 (`designs/order.md`, §4). Two requests
cut one array. The one answered first fixed how the second piece's count
is written: `truncated_difference(truncated_difference(n, i), 1)` or
`truncated_difference(n, .Successor(i))`. `cut_by` (`moves/sliced.rs`)
compares the piece's count with the request's by `same_number`. Where
only arithmetic proves them equal (`SameNumber::ByArithmetic`), it says
LUS4008, "not of one type". Order 8 now takes the requests in the order
written, so the order of the work no longer picks the form. The answer
still rests on a form one cut chose for another. Rows 55 and 60 stand
beside it, in the same reading.

**The sources.** Rocq and Lean compare types indexed by a number by
conversion. A length equal only by a lemma needs a cast, written by the
user or by a tactic (recalled). Verus and Dafny compare lengths by the
solver and index no type by them (recalled). So a checker that writes
the index itself writes it as the consumer asks.

**What refuses it.** No type: the two counts are equal values of
`Natural`. The text decides it. `language/tokens.md`, Cutting and
mending: the checker cuts "with nothing written, where Decided
arithmetic proves the cover". The cut is the checker's to write, so the
piece may be written at the count asked.

**The move.** In `cut_by`, the `ByArithmetic` arm cuts at the count
asked, as the `NotProved` arm does. The piece is then of the type asked
as written. What is left after it is a range of zero cells by
arithmetic, which a later request or the mend takes as any piece. About
+5 −8 lines in `sliced.rs`. It is to be checked on 806 under
`FirstFirst` and on `pairs.sh tokens` and `memory`, since a range of
zero cells left as a token is new there.

## 4. The readers that may say "no" of an unknown

**The defect.** A reader of the rules that answers "no" where the value
is an unknown not solved yet. A later solution could make it "yes", and
nothing reads again. r1 to r3 of `designs/order.md` were three. The tidy
counts 104 such marks, 68 in the rules and 36 in the checker
(`tidy/src/counts.rs`, `as_it_stands`). Each says its reason, and only a
review against the reason finds a false one.

**The sources.** Agda's `ignoreBlocking` is again the one named way past
a blocker (read). Lean's `isDefEq` answers false where an mvar is not
assignable at the current depth, and `postpone` is the caller's
(recalled). No source counts its readers by reach.

**What refuses it.** No type: "no" of an unknown is right where the
reason holds (a value of a block that stood, a variable with no value).
A count sorts them. Every one of the 104 reads through one of two
doors: `Value::as_it_stands`, or `Value::without_a_wait` for the maker
of `Settled` (`luminus_values`, `value.rs`; the tidy's question
`as_it_stands` names both). There are 420 calls under the 104 marks.

**The move.** Yes, they can be sorted as Order 0 sorted its 21 places.
It takes one probe, not 104: `#[track_caller]` on the two doors, and a
count by caller of each call whose value is `ValueForm::Unknown`,
written at the run's end beside the costs. The caller's line maps to its
marked item. About +25 lines, not landed (as `order/count.patch`). Then:

- A mark reached 0 times on the quick run and on `tunings=all` of
  `library/` and `examples/` is a reader that never meets an unknown. It
  takes `Settled`, or answers `Wrong::malformed` on an unknown, as Left 1
  did for `waits_on_constant`.
- A mark reached is read against the text, as rows r1 to r3 were.

## 5. The walk read in another sequence than the text

**The defect.** 9 of the 17 fixes of the order (`designs/order.md`, §2):
`b669fbba9`, `a5fae532d`, `4309497cf`, `befd8479c`, `bd871d228`,
`b94fb364b`, `cb028415d`, `f128cd92f`, `18fe70873`. Each put the walk in
the order a sentence of the text names.

**What each one ordered.** None is the order of two parts of the
source. The parts of each form already stand in the order of the text:
the parser gives them in source order, and the dispatch walks them so.
Each fix ordered an *event* against the walk of a part:

- a row pressing the scrutinee's type;
- a meeting beginning;
- a scrutinee's statement ending;
- a call meeting its result;
- the binding of written names;
- a call announced against its instance written;
- a refutation logged;
- a role checked.

So a table of each form's parts in the order of the text, read by the
walk and by a test, would have refused none of the 9. It holds what the
syntax tree holds already.

**The sources.** Lean's elaborators are code, and their order is the
code's. Its tests pin messages, not orders (recalled). The elaboration
zoo's `checkEverything` orders postponed checks, not events (cited in
`unknowns.rs`). None reads its order off a table.

**What refuses it.** No structure in the walk. The walk is code: one
function for each form. A walk that interpreted a table of events would
move every rule's order into data, with no case gained. A net on the
events can. The forms with events among their parts are 6 of the 29 (22
expression forms and 7 statement forms):

- a `match`: scrutinee walked, its statement ends, meeting begins, rows;
- a call: result met, entries, announced, instance written;
- a label or a loop: its entry, its ends, the meeting read;
- a binding: the value, the names bound in binding order;
- a role's body: given, then checked;
- a refutation: its end, then logged.

**The move.** The checker logs each event with its form and node under
one more field of `Tuning` (no cost as written). A test of the runner
checks each form's log against its row of one table, the text's order
of those events. About +150 lines: an enum of about 15 events, the
table, the log calls and the runner's check. It would have caught the
shape of 8 of the 9, each a pair of events out of the table's order.
`b669fbba9` is a press made where no row splits, not an order of two
events: the table holds no condition, and the rows' own rule refuses
it now. A new event not in the table is refused by the test, which
names the form.
