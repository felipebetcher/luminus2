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

**What the probe found** (Left 4.4, 8 December). The marks of items
were 103: 68 in the rules, 35 in the checker. On the quick run (883
programs) and on `tunings=all` of `library/` and `examples/`, 33 are
reached and 70 are not. 53 of the 70 now read through
`Value::as_it_stands_or_fault`, which refuses an unknown as malformed,
and need no mark: 50 marks are left, 34 in the rules and 16 in the
checker. Counted by item, the calls through `.map(Value::as_it_stands)`
read as closures. The probe does not run the meetings: every meeting
of `tests/` (107,438 rewrites) found 80 that meet an unknown at a place
of the rows of a `match` whose scrutinee is fixed later
(`matching/scrutinee_fixed_later.lus`, `elaboration/woken_two.lus` and
4 more). The 6 readers of that reason keep their mark.

The 33 reached, by the reason each mark gives, with the calls that met
an unknown:

- The unknown goes on to a reader that waits on it, or that names it:
  `kernel/types.rs:375` (a sort pair, else the comparison) 29,507;
  `types/class.rs:525` and `:684` (`Shape::Unknown`, each property
  answers) 34,626 and 32; `arithmetic/numbers.rs:19` (open, named by
  `numeric_waits`) 7,951; `writer/applied.rs:442` (`type_fitted`)
  3,860; `types/class.rs:434` (`class_of`) 1,604; `kernel/typed.rs:1022`
  (the rule of a type) 327; `types/class.rs:1075` (the class) 7;
  `forms/declarations.rs:427` (compared whole) 4;
  `readback/writes.rs:416` (a sort of its own) 3.
- A step of a reading that stops at an unknown or reads past one read
  above: `reduction/weak_head.rs:45` (the opening itself) 833,255;
  `readback/writes.rs:120` (after `type_of_waiting`) 14,466;
  `kernel/typed.rs:731` (the suspension of a term, as kept) 1,943;
  `equality/reading.rs:436` (an atom of decided equality) 704.
- A question of the form as written, where an unknown answers "no":
  `types/mentions.rs:393` (mentions a variable or a member) 511,190;
  `types/goals.rs:117` (a variable read through its value) 17,300;
  `types/walk.rs:923` (an argument the walk made) 13,426;
  `types/calls.rs:28` (the callee, a function the instances give later)
  7,056; `comparison/questions.rs:322` (holds no occurrence of the
  scrutinee, syntax.md, Refinement) 2,429; `asking/unify.rs:1843` (an
  equation of addresses) 1,165; `asking/unify.rs:880` and `:822` (no
  pattern, the pair stays blocked) 214 and 32; `use_count/constant.rs:545`
  (the value a local was taken from) 168; `readback/quote.rs:2327` (no
  call judged at its site) 54; `types/walk.rs:1374` (a part occurs) 18;
  `tokens/moves.rs:873` (an operand as it is) 15.
- Read where the reading cannot wait: `termination/arguments.rs:45`
  (where the open entries are filled) 334; `reduction/checked.rs:212`
  (where a binder is entered or the replay reads) 2,858;
  `forms/declarations.rs:252` (the class a declared type writes) 7.
- An answer that claims the least, or that the order written or another
  rule makes good: `state/roles.rs:583` (`call_read`, the order
  written) 16,010; `use_count/action.rs:347` (`NoTerm`) 2;
  `functions/function.rs:876` (the function's own type solves it) 1.
- Read at the request's arguments, as the text now says:
  `asking/token_requests.rs:220` (a binder of a type not known waits
  where its argument is fixed) 4.

The 17 not reached by the probe that keep their mark:

- Reached by the meetings, a place of the rows as made, a scrutinee
  fixed later among them: `patterns/rows.rs:319` (`written`), `:530`
  (`placed`), `:552` (`bind_place`), `:645` (`alias_bound_first`),
  `patterns/tree.rs:390` (`branch`), `patterns/shared_bodies.rs:294`
  (`stood_for`).

- The words of a message, said where the reading stops:
  `places/operand.rs:525`, `statement_end/ends.rs:347` (an unknown left
  where the walk waited to the end, which nothing fixes now),
  `readback/quote.rs:1054`.
- The door of `Settled` itself: `reduction/weak_head.rs:168` and `:228`.
- An unknown already answered as one: `rules/positive.rs:318`
  (`Refusal::Stuck`), `writer/applied.rs:484` (`written_fitted`, which
  waits), `use_count/constant.rs:195` (`StuckAt::Unknown`).
- No way to say a fault: `kernel/reads.rs:71` (`scope_local`, read by
  `?` on an option in closures), `kernel/scope.rs:579` (`named_in`, 11
  callers, no result), `termination/holds.rs:758` (drops its errors
  whole, so a fault would read as "no").

**The 33 read against the text** (Left 4.7, 8 December). Each reader and
its callers were read in the code. The programs that reach each were
found with a probe of my own at the two doors, which named each caller
once for each program of `tests/`, `library/` and `examples/` (802), not
landed. The prelude alone reaches 21 of the 33, so those are read by
their receivers and not by the programs that reach them.
`use_count/constant.rs:545` reads through `.map(Value::as_it_stands)`,
whose caller the probe does not see. "Holds" with a program: the
program, written both ways, says the same. "Argued": no program was
found either way, and the reason is the code's and the text's.

| Reader | Verdict | The receiver, the sentence or the program |
|---|---|---|
| `kernel/types.rs:375` | holds | any pair but two sorts goes to `fit_or_waits`, whose comparison answers blocked where its reading met an unknown (`different_after`), and the step waits (`Compared::Waits`); `same(a = T, b = u64)` with `T: free Type` is accepted written either way |
| `types/class.rs:525` | holds | `class_of`: the walk's `leaf` of `Shape::Unknown` is `Refusal::Stuck` |
| `types/class.rs:684` | holds | the same walk (`counted_class`) |
| `arithmetic/numbers.rs:19` | false "no", fixed | `numeric_waits` was asked only by a number written. `read_as_number` read a sign not fixed as signed: `w = word(); natural_only(n = w); v: u64 = w;` was LUS2001, and accepted with the last two statements the other way. The word now waits on its sign (`Step::Word`). `tests/operators/sign_fixed_later.lus`, `574276220` |
| `writer/applied.rs:442` | holds | an unknown's type is its entry's (`type_of_value`), fitted by `has_type_or_waits` |
| `types/class.rs:434` | holds | `class_of`, `Stuck`; its one caller that reads `Stuck` as "no proposition", the `leaf` of a function type, claims the least |
| `kernel/typed.rs:1022` | holds | its entry's type, then `is_sort`, whose `settled_head` is `Stuck` on an unknown sort |
| `types/class.rs:1075` | holds | `counted_class`, the walk; reached by `inductive/declared_types.lus` and 3 more |
| `forms/declarations.rs:427` | holds | the unknown is the hole of a declared type, compared whole by `has_type_or_waits`, which fills it with the former's own type (`inductive/declared_types.lus`, `Filled: _`) |
| `readback/writes.rs:416` | argued | the entry is given the unknown itself as its type, so it is of whatever solves it; only a sort written at the lowest level is raised. 1 reach, `memory/variant_cells.lus` |
| `reduction/weak_head.rs:45` | holds | the opening answers nothing of an unknown: it gives it back, a rule reads the head through `Settled` (`Stuck`), and every other reader is one of these marks |
| `readback/writes.rs:120` | holds | an unknown is answered by its entry's type (`type_of_value`, its arm `Unknown`), never by the form read for an application |
| `kernel/typed.rs:731` | holds | it asks whether the value kept is still its term's suspension; an unknown is none, and the term is evaluated again to the same value |
| `equality/reading.rs:436` | holds | a goal that holds an unknown a reading reads waits before the closure reads it (`closure`, `unknown_read`), and arithmetic's `Waits` answers first (`equal`); what is left is an unknown whose solution changes no answer |
| `types/mentions.rs:393` | holds | it answers `Mentions::Waits(unknown)`, not "no": `positive.rs` and `matching.rs` make it `Stuck`, `names_local` and `arguments.rs` count it a mention, `is_closed` asks `unknown_left` first |
| `types/goals.rs:117` | holds | `read_through` answers nothing: it gives the unknown back to its reader |
| `types/walk.rs:923` | holds | it asks whether a value is a variable the walk made; the rules solve no unknown, and those variables are taken back where the walk ends, so no solution is one |
| `types/calls.rs:28` | argued | memory.md, The record of a field: "The call is typed as a `Pointer` of that record", of a call of `outer`. The unknown callee is a key the table fills. A role member given `outer` is a binder in a generic body, typed by the member's declared type whatever the instance, and no body writes a key left to the table at a direct projection |
| `comparison/questions.rs:322` | holds | syntax.md, Refinement: "An unknown inside the expected type holds no occurrence of the scrutinee." |
| `asking/unify.rs:1843` | holds | the hypothesis is read first by `equal_sides` through `stuck_on`: one whose type waits is stuck and entered again once the unknown is solved, so the link is read again |
| `asking/unify.rs:880` | argued | syntax.md, Unification: "an unknown applied to distinct bound variables is solved, and any other equation waits", and an unknown "is solved only by what holds where it stands". An argument's unknown of the head's scope or an outer one is solved to what that scope holds, which `inverse` refuses (`of_scope`), so no solution makes the equation a pattern. One made deeper than the head could be solved to a variable out of the head's scope, and the pair, which waits on the head alone (`Solving::Waits(unknown)`), would not be asked again. Agda blocks a problem on every meta it holds, and Lean asks a postponed equation again at each pass (both recalled). The move: an argument that is an unknown is what the pair waits on, about 10 lines in `spine` and `inverse` |
| `asking/unify.rs:822` | argued | the same, for `spine`. Tried: `later(p = a, q = b)` with `p: P(n)`, `q: Is(n)` is LUS2002 written either way, since `k` is of `P`'s scope; no program made an argument's unknown deeper than the head. Reached by `library/arc.lus` |
| `use_count/constant.rs:545` | argued | a local whose value is an unknown is bound to `_` or to a binder left out, which stands only where the value is not in the program (syntax.md, Holes); a variable held at `ghost` is no variable of the program (values.md, What is closed), so its being a constant closes nothing |
| `readback/quote.rs:2327` | argued | the unknown is written as its entry, which stands in its statement's environment: a call its solution holds is read where the locals stand, which is what the lift gives a call. 8 reaches, `concurrency/` |
| `types/walk.rs:1374` | argued | it decides only how a walk goes on into a type met again inside itself; the answer of a walk that met an unknown is not final (`take_not_final`). 1 reach, `meetings/quotients.lus` |
| `tokens/moves.rs:873` | holds | an unknown is written as a part at its own type, a function or a tuple at the binder's: the same value, only the term written differs |
| `termination/arguments.rs:45` | holds | read where every entry of the statement is found (`take_mentions`); `r = self(); s: Same(p, p) = r;`, the argument fixed by the next statement, is accepted as `r: Same(p, p) = self()` is, and reaches the reader no more often than the prelude |
| `reduction/checked.rs:212` | holds | values.md, What is chosen at compile time: "a `Type` binder or a binder of a family of types". `later(f = function (t) { .() }, s = u64)`, `S` fixed by the later entry, is accepted, as with `S = Type` written and with the entries the other way |
| `forms/declarations.rs:252` | holds | syntax.md, Read where it stands: the `type` is read against its declared type `_` as it stands, and its own type fixes it. `Holed: _ = type { …, Node(inner: Box(Self)) }` at `Box(T: free Type)` is LUS2019, as the same `type` with no declared type is; `Written: free Type = …` is accepted |
| `state/roles.rs:583` | holds | syntax.md, Read where it stands (r1, Order 9): `call_read` reads in the order written, and a wait met out of turn is LUS9003 |
| `use_count/action.rs:347` | argued | theory.md, rule 6 of Rules: a call of "a function value that is not known" is no term. Tried: a `_` callee a later statement fixes is LUS2002 at its own statement, written either way, since a hole is fixed by its statement. 1 reach, `usage/kinds.lus` |
| `functions/function.rs:876` | holds | syntax.md, Read where it stands; its reaches are a definition `held: _ = function …` and a binding (`elaboration/unknowns.lus`), no entry: a lambda given as an entry waits (syntax.md, Lambdas) |
| `asking/token_requests.rs:220` | holds | tokens.md, The address: "The type of a binder is read at the request's arguments before it, as are the binders of the part and the content", so `F(Pointer(u64), p)` and `G(p)` of `G(x: Pointer(u64))` are searched alike. A binder whose type waits on an unknown waits for it where its argument is fixed; one left open chooses nothing. No program of `tests/` reaches the wait: a request that mentions an unknown waits before it is read. 1 reach, `loops/type_changes.lus`, its argument open; `tokens/a_former_at_a_pointer_has_its_address.lus`, `tokens/an_address_whose_type_a_later_entry_fixes.lus` |

The count: 33 read, 0 left. 1 false "no", fixed. 23 hold: 5 by a
sentence of the text, the others by their receiver or their reading, and
4 tried with a program written both ways. 9 are argued, with no program
found either way.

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

**What the net found** (Left 4.5 and 4.6, 8 December, on `main`). Two rows, the scrutinee (syntax.md, `match`) and the
call (proofs.md, Equal types), read in the whole run under the plain
tuning. First 40 programs failed, 76 faults. Two were the net's:

- A form read twice in a statement: a call inferred, then checked at a
  type, or read again after it waited. Each reading now begins with an
  event of its own, and the order is read within one reading.
- A `_` entry logged as an entry checked: a hole is found as a binder
  left out is (syntax.md, Holes), and the meeting does not count it.

Left then: 1 program, the walk's. `tests/equality/casts_after_the_result_is_met.lus`,
`given_between`, `transitivity(b = y, xy, yz)` at `x == z`. The result
`Equal(a, c)` names `a` and `c`, both left out, and the text's exception
is for a binder "whose entry is a name or a call": so the result is met
before `b = y` is checked. The walk checked `b = y` first, since `c`
stands after `b` in the telescope and the result was read under the
binders before the one asked. Lean meets no more (read,
`Elab/App.lean`, `propagateExpectedType`: it waits where the result
names an argument not elaborated). The rules of a call now read which
binders the result reaches, those it names and those their types read,
and make an unknown for each left out after the entry, which its turn
gives (`bbad8ebe3`, `checked.rs`, `result_met`). The order shows in
`tests/equality/a_binder_left_out_after_an_entry_is_met.lus`: an entry
`List(Natural)` given ahead of `U`, where the result fixes `T` to
`List(Content(Natural))`, is cast to it; before, it was refused
(LUS2001). The net then landed (`de63bb5bd`), and every program passes
it.
