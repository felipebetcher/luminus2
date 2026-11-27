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

Wave 3 is on `refactor/binders-as-values`, both groups merged. Every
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

Wave 4 is on `refactor/count-per-statement`, and `wave4.md` says where
it stands. Every part carries its record, and one neither taken nor
given up is refused in every build. A record taken where nothing is
counted is read for what it owes, which mutants of a default had
slipped through. The engine of the count is a value that runs over each
finished statement of a sequence of the definition's own, and reads
what is left where the definition is whole. The tests compare it with
the replay of the whole definition on every program. The search that
reads what the analysis left, the token given last and the brackets
are next.

## Open

- A comparison kept to wait (`Waits::Comparison`) holds the two types
  whole and is asked whole when woken. Its pairs would be enough.
- The places a cast goes along come from the cast's own walk of the two
  types (`casts.rs`, `differing`), not from the pairs conversion found
  apart, which carry no place in the type as written.
- Wave 4: what is left of the count over a finished statement is in
  `wave4.md`. The answers of the region keep what they read; what that
  left open is in `answers.md`. A term in an environment has one value,
  and a member one value under its mention; what that left open is in
  `values.md`.
- The deciders: a quiet question of the closure is a whole decision
  over every hypothesis in scope. A branch of cases refuted at closed
  values, and a failure that crosses an attempt inside a decision,
  still make their message under a quiet question.
- The oracle never tries an `OwnSort` mutant in place, so each is
  checked whole.
- `[0; n]` at a key `n`: the elaborator accepts `Equal(a, [0; n])` where
  `a` is `same(n = n, x = [0; n])`, and the kernel refuses the block
  (LUS9003), at `dad05eac` too: the two statements in a function of a
  key `n` are enough.
- A message's term gives each value it settles a whole budget of steps
  (`Check::steps_aside`), so its bound is the values times the budget.
