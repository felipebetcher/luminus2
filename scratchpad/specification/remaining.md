# What remains between the compiler and `language/`

Checked at `6828d7efd`. The programs the compiler gets wrong, each with
its cause, its size and what it matters for, are in `failing.md`. This
file says the counts and what remains that no failing program shows.

## The counts

| What | Count |
|---|---|
| The quick run | 899 programs, 0 failed |
| `OWED` (`luminus_cli/tests/runner`) | none, and none kept out |
| `tests/meetings/waits.txt` | empty |
| Meetings under `pairs=all` | 0 failed in `memory/` (`scratchpad/structure/pairs.sh memory`), where the 20 of B1 were |
| The closing run under the plain tuning | 2 programs pass the budget `steps` (`failing.md`, E1) |
| `RULES_OWED` (`coverage.rs`) | 4 rules, of `compilation.md`: a program that runs |
| `sections_have_refusals` | passes |
| Decisions open | none |
| Entries of `failing.md` | 27 open, 6 of them with no program, and 3 notes of the structure |

## What remains that no failing program shows

**The evidence of the facts of a capture.** A capture whose type has a
part left open is judged by the facts in the scope it stands in, which
the rules read off its environment themselves
(`luminus_rules_conversion/src/types/judgment.rs`, `facts_among`): the
locals and the fields of their records at any depth, O(those) once for
each capture that meets such a part. A decided hole is given its
hypotheses by the checker instead, and the rules read only those. The
same for a capture would have the checker write the facts it used in the
term, not in the log, since a block read from bytes must hold what its
check needs: GHC writes the evidence its solver found as bindings in
Core, which Core Lint checks; Lean and Agda elaborate an instance
argument into a written term. What is known of it:

- No obligation of the count goes to the checker: each is judged by the
  count from the class of a type (`luminus_rules_use_count/src/log.rs`,
  `judge`).
- The facts at a capture include the lambda's own binders and what its
  body bound before the mention, so the evidence cannot stand in front
  of the lambda.
- Kept in the log it would be a second channel beside the obligations,
  and a block read from bytes would hold nothing of it.
- A form that exists may carry it: a statement the checker writes in the
  lambda's body, binding the proof of `Capturable(P)`, which the rule of
  capture finds among the lambda's own statements and nowhere else.

A cache that stores blocks as bytes meets this first.

**One walk of a definition that calls itself.** A definition of a cycle
is walked once with no fuel, and walked again from its source with a
fuel binder where its lists do not go down (`luminus_checker`,
`termination/walked_again.rs`, `again_part`): whether the cycle needs a
fuel is known only once its bodies are walked, and the first walk keeps
no binder for it. One walk would give each definition of a block that
calls itself the fuel binder from the start, as a loop and a local
function have, its calls passing it on unchanged where a list goes down.
That changes the type of every recursive definition, the library's too.

**The steps of the walk as rules written as values.** A rule meets an
unknown anywhere inside it, and a wait passes up by `?`. Only the steps
keep one: each kind of `Step` (`walk/steps.rs`, fourteen) is a hand copy
of the arguments of the function that was running, and each waits by a
probe asked before its rule begins, a second reader of its rule:
`sort_waits`, `verdict_waits` with `kind_waits`, `split_waits` with
`fits_wait`, `code_waits` and `open_binder`, beside the `waits_on` of a
head at the sites of `postpone`. A wait no probe foresaw reaches the end
of the statement and is a fault. What a statement decides for the rest
of its block is read where it ends, through one door
(`waits/stages.rs`, `decided_for_the_block`). The rules hold the
structure that would remove the probes: a rule written as a value
(`luminus_rules_typing`, `parts.rs`, `Parts`, `PartStep::Rests`) reads a
part before it takes it, writing nothing, and where its reading meets an
unknown it answers `Rests` with its state and its parts held, so its
driver keeps the wait as data and only the reading is done again. Moving
a step onto it is writing its rule as such a value and keeping `Rests`
on any unknown in the one driver (`luminus_checker_asking`, `parts.rs`,
`driven`, which keeps only a part of a loop's head now). A closure run in
an attempt and kept where it waits does not serve: an attempt takes back
the region, the log and the unknowns, not the values a rule consumed.
Agda keeps one kind of problem per form and checks a postponed
expression again from its head (`TypeChecking/MetaVars.hs`,
`postponeTypeCheckingProblem`); Lean restores the state and elaborates
the syntax again (`Term/TermElabM.lean`, `postponeElabTermCore`); Idris 2
delays an elaborator as a closure (`TTImp/Elab/Delayed.idr`). None makes
a reader with no keeper impossible to write.

**A proposer and its rule read through one function.** Where a proposer
(a decider, the search for tokens, a stage, the rows, the meetings) and
the rule that checks it read a thing through two functions, the two have
parted: fifteen places were found so, in thirteen modules. No one door
serves them all, since each rule reads something else. What serves is
the form the fixes took: the rule's reading is one function, and it
returns a value the proposal is built from (`Settled`, `ByConstructors`,
`equal_sides`, `of_signature`, `binder_names`, `path_of`). Whether the
other proposers read through their rule's reader is not known.
