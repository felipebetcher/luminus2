# Wave 4: the count of uses over a finished statement

On `refactor/count-per-statement`, then `refactor/search-reads-the-count`.
The wave is not whole: this file is what a next session needs, and goes
when the wave closes.

## Where it stands

- **A part walked is taken or given up, in every build.** Both drivers
  walk every part through `Check::walked` (the kernel's `infer` and
  `check`, the elaborator's `infer` and `check_against`), so every part
  carries its record. A record that holds events and was neither placed
  nor given up, nor walked inside a part given up, is refused at the
  replay (`Wrong::PartDropped`), in one pass over the records: each
  knows the record it was walked inside and where it stands.
- **A record taken where nothing is counted keeps what it owes.** It
  was placed nowhere, which dropped the obligations its walk logged
  (an erased walk still logs `Oblige`). That is why mutants of a
  binder's default were admitted. It is now placed, and the replay
  reads only its `Oblige` events (`Event::Part { erased }`).
- **The engine runs over each finished statement.** It is a value kept
  between its runs (`replay.rs`, `Engine`). The elaborator runs it at
  the end of each statement of a sequence of the definition's own
  (`statements.rs`, `count_finished`; `Check::count_finished`), and
  `settle` reads what is left. The kernel runs it once per member. The
  tuning `Replayed::Whole` replays each definition whole, and the
  programs net checks every program both ways.
- **The replay reads the log and writes nothing in it.** How a subject
  taken apart is held, and the slot of a record a pattern opens, are
  the engine's (`Paths::subjects`, `subject_held`) and the count's own,
  no more fields of `EnterSubject` that two analyses wrote and the
  engine read back.
- **What the search reads is compared, not landed.** The reading of the
  count ahead is on `refactor/front-opened-first` (`replay/ahead.rs`,
  `trail.rs`), and the search still answers by the index
  (`Check::spent`). Where a build has assertions, the search asks the
  reading beside the index and the two must agree
  (`Check::spent_compared`). `answer_last`, `OthersWalked`, `AsksAgain`,
  `given_last` and the brackets are as they were. The next section says
  where it stands.

## Where the piece of the front stands

On `refactor/front-opened-first`, from `refactor/kernel-shape` at
`ee30a56b`. The closing run of `ee30a56b` fails the 156 checks of
`meetings.md` and nothing else.

**The reading carried over.** `00685dc0` was carried onto the tip by
hand: the engine's cursor (`Cursor`, `Step`) is the wip's, and the stop
before a subject no rule took yet, which the tip added, is kept in
`run_engine`. Two changes to it:

- *It asks the index's question.* The wip read `Uses::refuses`, whether
  a use of the slot would be refused, which a use of a part of it
  answers yes. The index answers whether the path or a whole it is part
  of was used, and a caller asks the parts itself (`spent_whole`). The
  reading now asks that (`Uses::used_on_the_way`). With `refuses`, 554
  checks of meetings differed (`usage/paths`, `usage/erased`,
  `usage/record_of_no_field`, ...): a record whose two fields an end
  used, asked whole.
- *A part a waiting step holds is read where the step stands*
  (`held_by`). The value of the end of a branch whose ends meet is
  walked where its rule asked it and held by `Step::Meet` until the
  meeting is decided; nothing placed it, and the reading went past the
  end and read the end of a `take_statement` of the branch without its
  start, refused, and stopped short (`memory/constants` under
  `under-waiting-match`, `under-default`, `binding-with-else`: a read
  through a `Frozen` in a branch).

**What the comparison says.** It runs where the environment names
`LUMINUS_SPENT_COMPARED` (`Check::spent_compared`), so the closing run
stays the stage's. Over every program of `tests/` as written, 18,070
questions, the two agree and the reading never waits. The closing run
with the comparison on (`c914865f`) fails 418 checks of meetings beyond
the 156, each on the assertion. Most are `usage/paths` and
`usage/erased` under nearly every rewrite: after `.(first) = pair;` the
index answers that `pair.second` was used (the opening), the reading
that it was not. The two questions part where a record was opened into
names: the index answers them with `opened_into_names` and
`spent_through_field` beside `spent`, which the reading folds into the
slots. So the comparison has to be of what the callers conclude
(`spent_whole`, `live_held`, `request.rs`), not of `spent` alone. Run on
seven programs alone, where the store of records answers fewer checks,
the rest is 10 checks in two shapes:

- `memory/constants` and `tokens/parts` under `bound-local` with
  `under-waiting-match`, `under-default` or `binding-with-else`: the index
  finds a use the reading does not. In
  `match meeting_where() { .Here { { meeting: u64 = { answer.pointer.dereference }; meeting } } .There { ... } }`
  the use is in a part walked where its rule asked it and done, inside
  the record of the block of `meeting`, which is walked apart
  (`loops.rs`, `writing_part`: a block is a meeting of one path); no
  rule took it yet. Reading every such part at the end of the record it
  was opened inside, as `place_early` would, makes 57 checks differ
  the other way: such a part is often taken elsewhere. This is the
  piece itself: the part has no place until its statement in front
  has one.
- `matching/match_ended` under `under-or-pattern` with `bound-local`,
  `through-loop`, `tuple-field` or `tuple-pattern`: not read yet.

**The statement opened first is not done.** What the code showed:

- In `writing_part` the part is bound in front only where the meeting
  decides a tuple (`meetings::decide` answers it); otherwise it stays
  where it stands (`expression::checked`). So opening its statement
  before the walk means binding it in front whatever the meeting
  decides: a change of the term where nothing crosses.
- `front::bind` opens a front of its own (`in_front`). Opened before
  the walk and again at the bind, the second `Front` is logged between
  the walk and the take, which a part placed early refuses
  (`Misplaced`): the bind needs a form that writes into a front already
  open, the first step of turning `in_front` into a mark.
- The scrutinee of a `match` and the value of a binding by a pattern are
  bound in front only where they give a new value, which the verdict
  says after the walk (`front::named`). Opening first means a statement
  for every such part that is not a variable, a name the rows then take,
  and a `match` on a name refines the name and not the value: that has
  to be shown to move no answer.

**Next.** Merge `origin/refactor/kernel-shape` (`1d6e36ff`, which
passes the closing run whole; the entry of the statement in front, an
unknown its meeting solves, is made through `unknown_in` as
`stated_value` now makes its own). Move the comparison to what the
callers conclude. Open the statement of a writing part first (always bound,
its type the meeting's unknown, `bind` into the front already open),
and run the comparison on the meetings again: the first shape should
go. Then the second shape, then the reading answers, then the index
goes (`spent_through_field`, `opened_into_names`, `fields_out_of`;
`spent_whole` asks the slots of the parts through the reading). The
programs owed below are still owed.

## The audit of parts read and never taken

With every part walked apart and the refusal in place, these were found.
Each is settled where it stands:

- a declared type (`DeclaringType::answer`) is taken in its erased
  position and handed back;
- a hypothesis a branch states, which the kernel's driver reads for its
  value, is taken where the rule entered for it (`stated_type`);
- a term written back (`read_back`) and a proof solved (`solve_proof`)
  stand in the block where they are written, so each is taken where it
  is read;
- the elaborator typed a constructor's type with no binders outside any
  rule, and now drives the rule of a declared type (`definition.rs`).

The 158 replays the session before counted did not come back: with
records taken in an erased position read for what they owe, every
program, mutant and meeting passes.

## What the code showed

**Records are placed at their take, so the order of the log is known
only then.** A sequence that is the body of a part is in the record of
that part's walk, which its rule places only once the whole part is
walked. So an engine that follows `Part` events can't reach a
statement until the definition is whole. The engine therefore places
early the records still being written around a statement
(`Count::place_early`): each at the end of the record it was opened
inside. That is right only for a part walked where its rule asked it
and taken there with nothing logged between. Two things can break it:

- a part whose place a later rule decides (an operand, a scrutinee the
  rows take). The elaborator walks these through `Check::walked_apart`,
  and a chain that holds one is never placed early;
- a part bound in front of its statement (`in_front`), whose record
  moves into the `Front` of the statement. Any part inside a statement
  of another sequence may be. So the engine runs only at the statements
  of a sequence that is a part of no statement of another: the value of
  the definition, the body of the function it is, a branch of the
  `match` it is. A statement of a nested block is read with the
  statement around it.

A record placed early and then taken elsewhere, or given up, is refused
(`Wrong::Misplaced`). No program reaches that.

**A statement is finished only where no unknown is open.** The replay
of a class that waits on an unknown refuses (`FaultKind::Waits`), and a
later statement may solve it. So the engine runs only where every
unknown made since the definition began is solved, a kind found, or
dead (`Unknowns::solved_so_far`, a cursor that only moves forward,
outside attempts). On the base, 262 of 1119 statement ends had one
open: binders a call left out that a later statement fixes (`a`, `b`,
`K`), holes, and types made for a value. Those statements are read with
the next statement that ends with every unknown solved, or at the end.
Telling which open unknowns the count reads would count more statements
where they end. It needs the replay to say it waits before an analysis
changes its state, which it does not.

**The other two obstacles of the note before, settled.**

- Refinements: `Region::restore` moves to any node of the tree. Each
  run stands under the engine's own refinement and gives the walk its
  own back after. Lifting the walk's refinements drops the answers kept
  under them, which only costs work.
- Attempts: the engine runs only where no checkpoint is open
  (`Check::attempts`). So an attempt never spans a run, and `Count::back`
  never has to take the engine back. A walk taken up inside an attempt
  given up is open again (`Count::closed`).

**Step 2 as written was not done.** Every part carries its record, and
both drivers walk a part the same way. The events of the positions are
still logged where a rule enters them (`EnterHeld`, `EnterResult`,
`EnterConstant`, the placeholder of a subject), not written by the take.
Steps 3 to 5 do not need that change: the positions are logged in the
rule's record, and the take places the part inside them. Moving them to
the take changes about seventy places that enter a position, and the
indices other events name (`Entry`, `Subject`). It would make a
position and its part one event, and would drop the placeholder that
`take_subject` rewrites.

## What is next

**Step 4, what the search reads.** Built and measured on
`wip/search-reads-the-count-ahead` (`replay/ahead.rs`, `trail.rs`): the
engine reads on from where it stopped, with the count of uses alone,
under an undo trail of `Paths` and `Uses`, to where the search stands,
and the search reads the slot of its path (`Uses::refuses`, the
question `consume` asks before it fills a slot). So the joins, the
refinements, a field a pattern bound and a record opened are the
count's own, and `spent_through_field`, `opened_into_names`,
`fields_out_of` and the index would go. What may still change is read
under a point it is taken back to: a subject not taken yet, a constant
standing not ended, a record nothing placed, a part that waits to be
taken up. A class that waits stops it and the search waits; a position
whose class waits is read as one that waits (`At::Waits`), and only a
use of a value used once inside it, or a part whose place reads that
class, asks the class again. A binder whose class waits is the same.

What it showed, on one check of the base and of `tests/tokens` and
`tests/memory` (each run holds the base):

| | base | tokens | memory |
|---|---:|---:|---:|
| Questions of the search (`spent` among them) | 135 (104) | 794 (650) | 1979 (1205) |
| Events logged past the engine, by question, mean and most | 38, 106 | 35, 131 | 59, 309 |
| Uses of the local asked read past the engine | 47 of 98 | 272 of 562 | 811 of 1871 |
| Questions after a subject not taken yet | 76 | 589 | 1382 |
| Questions inside a part walked apart | 69 | 314 | 193 |
| The reading and the index differ | 0 | 0 | 0 |

So a third to a half of what a question reads is in the statement in
work, and most questions stand where positions around them are not
written yet: the kind of a subject is said only once its part, which
holds the search, is walked. Over every program of `tests/` as written
the two answer the same and every program passes. The net of meetings
does not: ten rewrites differ (`matching/one_buildable.lus` and
`modules/loose` under `tuple-field` and `tuple-pattern`,
`memory/constants.lus` under `as-constant` with `under-default`,
`under-waiting-match` and `binding-with-else`). There the reading goes
into a record being written that a later rule places, a branch the rows
of a `match` walk apart, at the end of the record it was opened inside,
and reads the end of the `match` without its start. The count can read
a part only once its rule placed it: before that, neither the positions
around its uses nor the branches they stand in are in the log. This is
what stands in the way, and it is the same thing as step 2 of the
brief before (a position and its part one fact): either a part is
placed where it is walked, or the search reads only what is placed.

**Waiting.** Waiting on every part that waits to be taken up changed
seven programs (`concurrency/atomic_region.lus`, `loops/carried.lus`,
`meetings/used_once.lus`, `memory/binders.lus`, `memory/locals.lus`,
`memory/reading_is_knowing.lus`, `tokens/meetings.lus`) to LUS2002:
the end of a branch, or an exit of a loop, waits until its `match` or
loop is walked (`meetings.rs`, `Step::Meet`), and a search after it in
the same statement asks first. What such an end will use is known when
it waits (the tokens that cross, `met`), and is logged only when it is
taken up. So the reading on the branch above goes past it as using
nothing, and is taken back once it is taken up: the one part of the
criterion of waiting it does not meet. Waiting on a class does not change a program once
it waits only where the class is read: `levels/stated_reads.lus` asks
the class of an argument whose binder's type the token given last
fixes, a class the search itself decides.

**What the searches stand inside.** The parts not placed where a
search stands, by the place of the elaborator that walks them apart or
announces the subject, as questions of `spent` on one check (each run
holds the base):

| Part | Site | base | tokens | memory |
|---|---|---:|---:|---:|
| A part whose ends meet or that writes locals, bound in front as a tuple | `loops.rs`, `writing_part` | 50 | 250 | 86 |
| The value of a binding by a pattern or with `else`, which rows take | `statements.rs`, `statement` | 8 | 16 | 8 |
| The scrutinee of a `match`, which rows take | `expression.rs`, `match_` | 2 | 2 | 2 |
| An operand of an operation, typed before its rule is chosen | `expression.rs`, `walked` | 0 | 0 | 12 |
| The value written to a cell, an operand of `write` | `places.rs`, `held_at` | 0 | 2 | 25 |
| None | | 44 | 380 | 1072 |

A branch of a `match` is none of them: the step that asks it holds its
refinement while the driver walks it, and it is placed where it is
walked. The programs: `tests/tokens/meetings.lus` (196 questions),
`tests/meetings/used_once.lus`, `tests/matching/unreached.lus`,
`tests/memory/locals.lus` for the first; `tests/tokens/open_pattern.lus`
(`(h = got) = take();`) for the second; `tests/memory/reading_is_knowing.lus`
(`mutable total = total + 1;`) and `tests/memory/fields.lus`
(`mutable at.left = 5;`) for the operands. The ten rewrites the reading
got wrong are all of the first two.

The subjects not taken yet that searches stand after hide no place:
the value of a definition or of a statement whose type is found from it
(`definition.rs`, `typing.rs`, `bind_type`), the outer postfixes of an
expression (`expression.rs`, `operand`), a tuple a part bound in front
is opened by, and the steps of a written place. Their kind is a class
or a field read once the part is typed, and the reading went past them
with no wrong answer.

**What placing them where they are walked takes.** For the first two,
the rule of the part is known before the walk (a statement in front, a
name, rows), so nothing of the rules forbids it. What forbids it is how
a statement in front is written: after its part, since

- the statements its own walk binds in front come before it: in
  `match pick() { .Left { step(); } .Right { } }`
  (`tests/tokens/meetings.lus`, `erased`) the call `pick()` is bound in
  front of the statement before the `match` that holds it is;
- the type of the part is the result of its meeting, decided once every
  end is walked (`meetings.rs`, `decide`), and a value that gives a new
  value is known so only once walked (`front.rs`, `bound_local`, the
  verdict since its mark);
- the rows choose for a scrutinee a split, a name or the default branch
  it is given back to, after its type is known; a body two rows share
  is a join point whose call is given each name's place
  (`rows.rs`, `called`).

So a part is placed where it is walked only once a statement in front
can be opened before its part, with the statements its walk binds in
front standing before it, and its type an unknown its meeting solves:
a reservation that is not the last statement of the sequence, or fronts
that nest (in front of the part's own statement). That is a change of
`front.rs`, of the statements of a sequence in the kernel and of
`meetings.rs`, a piece of its own. The rows would then take the
scrutinee as a subject announced before it is walked, as a postfix's
subject is.

The operands stay walked apart: their rule is chosen by their types.
Nothing of the path a search asks is in one: an operand is a value of
the program, which holds no token, and a call that takes a token is no
term (rule 6), bound in front, where it is placed.

**So the wave closes with the index kept.** `Check::spent` and its
index are the search's account of the statement in work (`count.rs`,
What a path used), checked by the replay. The reading ahead, which
agrees with it on every program as written, waits on
`wip/search-reads-the-count-ahead` for statements in front opened before
their parts; steps 2 to 4 of the brief wait with it.

**Step 5, a token given last.** It waits on step 4: the search would
read the uses of the call's other arguments from their records.

**Step 6, the brackets.** `in_front`, `resume`, `computed`,
`definition_walked`, `found_at`, `as_at` and `aside` are as they were.
`found_at` and `as_at` serve the search, and go with step 4.

**Programs.** `tests/usage/counted_late.lus` holds statements counted
where their definition ends. Still owed: a use inside a walk taken up
in a later statement, and a token searched while an argument of its
call waits (step 5). A part read and never taken is a fault of a
driver, so no program reaches it. The kernel's test of it is
`a_part_walked_and_dropped_is_a_fault_of_the_driver`.

## Counts

One check of the base, `luminus check --root std=library
library/prelude.lus`, in the profile `cargo test` builds, two runs of
each:

| | `refactor/kernel-shape` (`955a75b2`) | this branch |
|---|---:|---:|
| Instructions | 21.82 G, 21.89 G | 21.96 G, 21.94 G |
| Most memory held | 49–50 MB | 50–51 MB |

The cost is one `Part` event and one record for each part. A record is
now 24 bytes.

The engine on the base: 1119 statement ends in a sequence of a
definition's own, 857 read where they ended and 262 read later. 1601
events were read at a statement's end and about 21,900 where the
definition was whole. Most of the base is declarations and bodies of
one expression, with no sequence. Each event is read once either way,
so no run costs the scope or the definition around it.
