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

## Open

- Wave 1 runs. Its counts may change the order of the waves.
