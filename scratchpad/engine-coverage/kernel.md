# The kernel's checks, against the engine's channels

Read from `compiler/crates/luminus_kernel` (admission only; the writer is
the proposer's). A read-only survey.

## The checks

| Check | Inputs | When | Decides mid-way on what may still change |
|---|---|---|---|
| Typing of each form (`typing.rs`, the table of `extension.rs`) | the term, the types of its parts, the block's stated data | per node, in source order | no, beside levels and the clock |
| Declarations (`admit.rs` `declare`, `define`) | a member's declaration | per member | class obligations held until every constructor exists |
| Evaluation (`evaluate.rs`, numbers, computation) | term, environment, refinements in force | on demand | reads refinements; fills lazy cells in place |
| Conversion and fit (`convert.rs`) | two values, the facts about levels | on demand | trials kept only if equal; level facts as they stand |
| Universe levels (`level.rs`, `facts.rs`, `ranks.rs`) | sort terms, variance, the proposer's ranks | facts per node; ranks and the table at the block's end | **yes**: whether a fact can stand, whether two mentions are one, from the facts so far |
| Classes (`class.rs`, `walk.rs`) | the type's value | on demand per binder; obligations at the declarations' end | provisional answers that lean on an outer assumption are not kept |
| Count of uses (`count.rs`, `replay.rs`) | a log the typing writes | logged per node, replayed per member | the walk reads ambient counters (`erased`, `given_whole`, `captured`) |
| Termination (`termination.rs`) | stated lists, mentions and arguments | logged per node, checked per member | `callee`, the mention typed last |
| What may not end (`holds.rs`) | `Holding` carried by parts | per node, checked per member | no |
| Actions (`action.rs`) | stated acts, reasons, what a function body ran | per call, checked per member | a call reads what its callee's body ran (`Region::ran`) |
| Positivity (`positive.rs`) | every field of the block's types | once per block, a loop until stable | no (a round) |
| Match and unification (`matching.rs`, `unify.rs`) | scrutinee, constructors | per `match` | refinements: scoped "what is x now" under a branch |
| Known names and computation rules (`known.rs`, `computation.rs`) | the block's stated roles and rules | before the walk and per member | no (static) |
| Decided arithmetic and judgments (`decided.rs`, `judgment.rs`) | goal, hypotheses, certificate | per node | no |
| Layout, copies, instance cycles (`memory/`, `copies.rs`) | demanded copies, stated layouts | on demand, copies at the block's end | no |

Kernel runs have no unknowns, no search and no choices: the only thing it
chooses is through the proposer's `Ranks`.

## Order the kernel fixes on static data

The clock: a member sees the members declared before its position, and
what unfolds follows the position (`Run::declared`, `Run::whole`); a move
of the position forgets every memo. Order by the text, which a question
can carry.

## Shared state, by the kind it is

- Grows only: the region's arenas (closures, rigids, tuples, levels...),
  the level facts.
- Filled once in place: lazy cells of evaluation (neutrals, suspensions).
- Memos of pure computations, kept only where nothing read rested on a
  refinement (`types`, `walked`, `equal`, `stuck`...).
- Scoped, by the walk's nesting: refinements in force, positions of the
  count (erased, tracked), callers.
- Accumulated over a member: the count log, mentions, what may not end,
  reasons, captures, demanded copies, `ran`.
- Budgets: spent, never given back; a limit only refuses.
