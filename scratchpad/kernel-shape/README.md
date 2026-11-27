# The kernel's shape

The round that gives the kernel its shape before more of the language is
built: the kernel answers and never calls whoever runs it. Its work
lands on the branch `refactor/kernel-shape`, and `main` moves when a
stage is whole and passing.

The plan and the notes on how other systems solve each problem are in
`/Users/me/dev/luminus2/reference/notes/` (`00-plan.md` first), a folder
git ignores, so it is on one machine only.

## Settled

- One implementation of each rule, in the kernel. The elaborator has no
  evaluator and no converter of its own, and builds through the kernel:
  what is concluded was made by a kernel function.
- The defect to remove: the rules carry the elaborator's concerns. They
  type, count uses, decide actions and write the node in one pass, and
  call back into the elaborator through `Run`. Unknowns stay the
  elaborator's.
- No scheduler, no rule as a task, no hole in a shared store. The
  elaborator walks the source in order, keeps a step that waits where it
  stopped, and runs its stages where a statement ends.
- The walk of a finished term runs on every check until the new shape
  has checked the whole library and every mutant of the oracle with no
  disagreement.
- The order in which conversion unfolds is no rule of the language.
- A certificate may differ between two runs; an answer may not.
- The tests are the programs of `tests/` and the nets over them. The
  older compiler is no oracle.

## The waves of stage 1

| Wave | Pieces | The state to reach |
|---|---|---|
| 1 | The overflow in the rank check; the three counts; conversion with three answers | A forged rank is refused, with a test. The numbers exist. Conversion calls no one, and what "blocked" is is written |
| 2 | `call` as a value with `next` and `give` | The pattern of a rule as a value is in the code and in the text |
| 3 | The other rules that take a closure, in two groups | No rule calls the elaborator |
| 4 | The table of positions and the analyses over a finished statement; memos that keep what they read | The count comes from the finished term, the token search reads what the analyses left, and the O(depth squared) case is gone |
| 5 | An unknown as an entry of the context | The kernel is no longer generic |

Stage 2 is the records of a block kept across runs.

## Where the waves stand

Wave 1 is landed. A forged rank is refused, with its operator in the
oracle. Conversion answers equal, apart or blocked and calls no one
(`luminus_kernel`, `undecided.rs`); apart holds nothing, and where two
types differ is a question of its own, which the cast asks. A failure
of a decider keeps what its message is made from. The counts are in
`reference/notes/09-counts.md`: the waves are done for the structure,
since moving the analyses out of the typing walk saves almost no time.

Wave 2 is landed. The rule of a call and of a tuple is a value its
driver advances (`luminus_kernel`, `call.rs`, whose top says the
pattern), and it hands nothing to its run.

Wave 3 is landed. Every
rule of typing with parts is a value: the telescopes and the function
(`binders.rs`), the statements of a sequence, the join point and the
label, the rules of a declaration and `checked`, the `match` and the
statement that takes a value apart, the rules whose premises are parts
(`parts.rs`). No rule calls the elaborator. No function of the
kernel hands what conversion left blocked to whoever runs it: a
question answers it beside its answer (`Fitted`), and the elaborator
solves from the pairs in one place. The value moves between the steps
of a rule by value, so a part from one rule cannot be given to another,
and the elaborator answers a blocked step at once and never keeps a
rule waiting.

Wave 4 is landed as far as the kernel's rules reach. Every part
carries the record of its walk, and one neither taken nor given up is
refused in every build. The engine of the count is a value that runs
over each finished statement of a sequence of the definition's own, and
reads what is left where the definition is whole; the tests compare it
with the replay of the whole definition on every program. The answers
the region keeps say what they read (`answers.rs`), and a term in an
environment has one value. What the wave did not reach is one piece,
below: the search for a token still keeps its own account of the
statement in work.

Wave 5 is in work on `refactor/no-run`: an unknown as an entry of the
context, and the kernel no longer generic. Steps 1 to 6 are landed: an
open entry is a row of the kernel's table, its scope is the environment
it holds, and the entries a check made are a list the elaborator reads
through one door. Step 7 is landed: the block in work is the check's,
the writer leaves it only frozen, and of `Run` only the type of
unknowns is left. `wave5.md` has the design, the order of the steps
and where each stands.

What is left runs in this order, one session at a time, since each
changes what the next one reads: the piece wave 4 left, then steps 8
and 9. The
piece wave 4 left comes before step 8 because it removes the brackets
of the count, which are five of the dozen functions of the kernel that
still run a closure of the driver, and step 8 turns what is left of
them into data.

## The closing run

The closing run (`cargo test -p luminus_cli --test programs --
tunings=all pairs=all`) runs where a wave lands on the stage, not only
where the stage closes: `check.sh` checks each kind of meeting once, on
the smallest program that has it, and five steps of this round each
broke a meeting of features that showed only on a larger one. `main`
passes it, and so does the stage at `1d6e36ff`.

## The piece wave 4 left

**A statement in front is opened before its part.** `wave4.md` has the
evidence. The search for a token asks what a path has left while it
stands inside a part bound in front of its statement (a part whose ends
meet or that writes locals, the value of a binding by a pattern), and a
statement in front is written only after its part is walked: the
statements its own walk binds in front come before it, and its type is
its meeting's result. So that part is in no place the count can read,
and the search reads an index of its own (`Check::spent`,
`writer/search.rs`). Reading the count ahead is built and unlanded
(`wip/search-reads-the-count-ahead`): it agrees with the index on every
program as written and differs on ten rewrites of the meetings net, all
inside such parts. With a statement in front opened first, its type an
unknown its meeting solves, the reading lands, the index goes, a token
left out is given in its turn (`answer_last`, `OthersWalked`,
`AsksAgain`, `given_last` go), and the brackets that are left go or
become steps. It changes `front.rs`, how a sequence writes its
statements, and `meetings.rs`. It waited for an unknown to be an entry of the
context, which steps 1 to 6 of wave 5 did, and it comes before step 8
of that wave.

## For a round on speed, later

Speed is not what this round is for: it is for the structure, and a
few percent of cost is accepted where the clearer design has it. What
was seen on the way and left, for a round that will be about speed:

- The type of each value given to an unknown by conversion is checked
  where it is given, about 2% of a check of the base (`wave5.md`).
- The notes of what a block reads, which the records need, cost a run
  that keeps no record about 4% (`block-records.md`).
- A quiet question of the closure of equality is a whole decision over
  every hypothesis in scope, and the reading of hypotheses into
  arithmetic repeats (`reference/notes/09-counts.md`, section 2).
- The class of a type is asked for a new key where the same former
  stands in two frames of equal values, and the memo of values keeps an
  entry for a term asked once (`values.md`).
- The engine of the count waits on any unknown open, so a quarter of
  the statements of the base are counted later than where they end.
- A message's term gives each value it settles a whole budget of steps.
- A walk of a spine spends no step (`Check::spine`, `head_call`), so
  no bound of steps catches a walk repeated at each level: only the
  time of the tests of depth shows it. A step for each level would, and
  moves every count of steps.

## Open

- A comparison kept to wait (`Waits::Comparison`) holds the two types
  whole and is asked whole when woken. Its pairs would be enough.
- The places a cast goes along come from the cast's own walk of the two
  types (`casts.rs`, `differing`), not from the pairs conversion found
  apart, which carry no place in the type as written.
- What the answers of the region left open is in `answers.md`, and
  what one value of a term left open in `values.md`.
- A rule still logs an event where it enters a position, and the take
  of the part could write it instead, at about seventy places
  (`wave4.md`). The engine waits on any unknown open, not only on those
  the count reads, so a quarter of the statements of the base are
  counted later than where they end.
- The deciders: a quiet question of the closure is a whole decision
  over every hypothesis in scope. A branch of cases refuted at closed
  values, and a failure that crosses an attempt inside a decision,
  still make their message under a quiet question.
- The oracle never tries an `OwnSort` mutant in place, so each is
  checked whole.
- The tables of the region past 2^32 entries: a magnitude refuses where
  the table of words cannot index it (`State::magnitude`), but the other
  tables and the runs of values (`Region::reserve`) stop with a fault
  there, as `luminus_structures::Id` does. The bound of space is asked
  at the turns of the machine, and between two a table grows by what one
  step makes; for them to refuse, each maker of a value answers a
  `Result`.
