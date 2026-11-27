# Wave 4: the count of uses over a finished statement

On `refactor/count-per-statement`, `refactor/search-reads-the-count`,
then `refactor/front-opened-first`. The wave's last piece is closed: this
file goes when the round closes.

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
- **The search keeps its own account, outside the kernel.** The kernel
  writes its log and holds nothing of a search; the search reads the log
  into an index of its own (`luminus_elaborator`, `tokens/index.rs`),
  and the kernel's count of the finished statement judges what the
  search wrote. The next section says why and what it rests on.

## The search's account

On `refactor/front-opened-first`. The search asks what a path has left
inside the statement in work, where parts are walked whose place a rule
says only where it takes them: the value of a block's end, which the
meeting there asks about before the sequence's rule takes it; a part
bound in front, written after its walk; a scrutinee the rows take. That
is how the rules are, not a defect of one form. A reading of the count
ahead of where the engine stopped was built to answer the search
(`wip/search-reads-the-count-ahead`), and the writing part opened
before its walk to give it a place (`wip/writing-part-opened-first`).
Compared on what each caller concludes, with records off, the reading
agreed on every program as written and parted on ten checks of the
meetings net with every pair, and opening the writing part first left
all ten: the value of an inner block, walked and done, is read by the
meeting at the block's end before its rule takes it. Placing every such
part where it is walked means binding it in front whatever its rule
decides, a binder the program did not write, and that moved an answer
(`Open` in `README.md`). So the account stays the search's.

- *The kernel keeps the log and a view of it.* `writer/logged.rs`
  gives the events as a reader outside the kernel reads them, where a
  record stands, and a stamp for each event, given once and never taken
  back (`Count::stamps`). Nothing of a search is left in the kernel:
  the uses by local, the fields bound out of a local, the `match`es
  open, where a search answered late stands, and `spent`, `as_at`,
  `found_at` went.
- *The index is a function of the log.* It reads the events logged
  since its last question, and before any question undoes what it took
  from events a checkpoint took back, which the stamps tell it
  (`Check::log_kept_through`). No caller resets it. Every mark of a part
  walked later goes through it (`index::later`, held by the structure
  test), and the one search answered late is asked where its part was
  marked (`stand_at`).
- *The count judges.* What the search writes on an answer is logged as
  any part, and the count of the finished statement refuses a token
  used twice or never: `luminus_kernel`, `tests/kernel.rs`,
  `the_count_of_uses_is_the_kernels_own`.
- *An index wrong at a join point, said before, was not.* Under an
  or-pattern the calls of the shared body's join point, `_(t)`, are in
  both branches, and the question that parted asked at the end of the
  block around the `match`, after them: `t` is spent there, as the
  index said, and the reading was the one wrong.

**A token left out is given last, and stays so.** A call whose binder
of a token is left out walks its other arguments first and asks the
search for the token after (`answer_last`, `OthersWalked`, `AsksAgain`,
`given_last`): the search must read what those arguments used, and a
later argument may bind statements in front that stand before the
token's moves, as the kernel's walk of the finished term has them. That
is an order of the rule of a call, and owes nothing to where the
search's account lives.

**The brackets left for step 8 of wave 5.** `resume`, `computed`,
`definition_walked` and `aside`. `in_front` is a mark
(`front_opens`), `found_at` went, and `as_at` is the index's.

**Programs.** `tests/usage/counted_late.lus` holds statements counted
where their definition ends, and
`tests/usage/used_in_a_walk_taken_up_later.lus` a use inside a part
whose type a later statement fixes, counted where the part stands.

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
