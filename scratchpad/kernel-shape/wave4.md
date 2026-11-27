# Wave 4: the count of uses over a finished statement

On `refactor/count-per-statement`. The wave is not whole: this file is
what a next session needs, and goes when the wave closes.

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
- Steps 4, 5 and 6 of the brief are not begun. `Check::spent` and its
  index, `answer_last`, `OthersWalked`, `AsksAgain`, `given_last` and
  the brackets are as they were.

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

**Step 4, what the search reads.** The search runs at the end of a
statement, before the engine reads it, and for a nested statement the
engine stands at the start of the statement of the definition around
it. So "what the analysis left" is the `Uses` state where the engine
stopped, and what was logged since must be read and not applied: the
rest of the statement in work, not only the arguments of the call. Read
whole, that costs the statement once for each search. A transfer that
answers for one local, over the events since, with the open branches as
`spent_after` keeps them, costs the uses of that local, as `spent` does
now. That keeps the index of uses. Weigh this before building it:
either the engine runs inside a statement, at the granularity of parts
taken, or the index stays and the search reads it for the statement in
work alone, beside the `Uses` state for what came before.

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
