# Proof tracks

The engine's Rust is written once, when the statements `NECESSARY.md`
lists are proved; the proving stops there. Eight tracks prove them side
by side, from the tag `engine-model-contract-6`, and none waits for
another. This file says who proves what, and what a track does in each
case it can meet. How to build, look up a helper, edit a `.v` file and
name a theorem is in `README.md`; how to write a finding is in
`fixpoint/FINDINGS.md`.

## Who proves what

A track proves the statements of its row that `NECESSARY.md` lists as
open at the tag, in the order that unlocks the most of the rest.

| Track | Branch | Statements |
|---|---|---|
| reads | `explore/necessary-reads` | the open `sound_`, `grows_` and `rises_` of `Ask`, `MakeHole`, `MakeDecided`, `Post`, `Require`, `AtLeast`, `FinalValue`, `Bound`, and `ends_read_groups`; it owns `chains_nest` and `chains_rise` |
| tell | `explore/necessary-tell` | those of `Tell` and `Ret`; `meeting_grows`, `meeting_joins`, `meeting_reads_groups` |
| heads | `explore/necessary-heads` | those of `HeadOf`, `Decide`, `TellFact`, `Attempt`; it owns `covered_refl` |
| barrier | `explore/necessary-barrier` | `barrier_stays`, `frozen_stays` |
| order | `explore/necessary-order` | `alike_steps_alike` |
| waits | `explore/necessary-waits` | `waits_on_is_enough`, `reads_see_the_closure` |
| classes | `explore/necessary-classes` | `one_head_parts_one`, `frame_untouched` |
| explanation | `explore/necessary-explanation` | `explains_every_refusal`, `explains_only_refusals` |

A statement over every verb may be split by verb, with each verb's case
as a lemma of its own; the track that owns the statement assembles it.

## Landing

A proof lands as soon as `Print Assumptions` says it is closed under the
global context. Merge `origin/explore/engine-model` into the track's
branch, run `sh check.sh`, push the branch, then push it to
`explore/engine-model`. The pre-push hook builds first. A push refused
because another track landed first: merge again and push again.

## A lemma another track owns

Look it up first (`sh lemmas.sh`). If it is not proved yet, don't wait
for its owner: prove it yourself. A lemma proved twice costs nothing the
Rust will see, and the duplicates are cleaned once the set is proved.
The engine is different: `Engine.v` is what the Rust copies, so a cause
there gets one mechanism (below).

## A statement that is false

First show it on the search: a state it reaches, or a check that fails.
The search runs one language, so a state it cannot reach may still be
reached by another language that keeps the laws. Only a counterexample
on a state no run of any lawful language reaches is a premise missing;
where such a language reaches it, the engine is wrong, and a program of
that kind goes into the search.

- **A premise missing, which holds on every state the search reaches.**
  Add the premise's check to the search, in the track's own
  `search/checks_<track>.ml` (`search/README.md`), and run it. If it holds, prove
  the statement with the premise as `name_given`, write the finding, and
  go on. Nothing else is affected: the contract takes these premises
  once the tracks are done.
- **Anything else: the engine is wrong.** This is what the set exists to
  find, and you fix it, whatever its size: you know the defect better
  than any session that would read about it. See below.

## A fix of the engine

1. **Find the cause.** Name it as a fault of the structure, not of the
   place where it showed. Read the causes of `fixpoint/FINDINGS.md` and
   the open entries of `fixpoint/findings/`: a finding of the same cause
   is the same fix.
2. **Claim it before you start.** Push a file
   `fixpoint/findings/fixing-<cause>.md` that names your track and the
   findings it covers. If a claim of the same cause is there already,
   don't fix it: go on with your list, and take that fix when it lands.
   Two sessions that fix one cause apart write two mechanisms for it.
3. **Fix the cause, so the whole kind cannot be written again**: one
   general mechanism, not a case beside the others. Add the search
   programs that show the defect, and if the search missed it, say why
   and close that gap too.
4. **Land it** when `check.sh` builds and the whole search passes with
   every check. A proof the change breaks is repaired where the repair is
   mechanical; otherwise it is removed, not admitted, and listed with its
   track in the re-prove list of `README.md`. Merge
   `origin/explore/engine-model` and run both again before you push. In
   the same commit, remove your claim and the findings the fix resolves,
   and add the cause to `FINDINGS.md`.
5. **Go on with your list.** Say what the fix changed in your report.

## A proof that is stuck while the statement holds

When two ways of proving it have failed, name the lemma that is the hard
part, prove the statement from it as a premise, land that, and say so in
the report. Another session then takes the lemma, and the track goes on
with its list.

## The report

A track ends its turn with a report when its list is done, or when a
lemma is left to another session. The report gives:
- each statement proved, and the commit that landed it;
- each finding, its file, and whether it changes the engine;
- each fix of the engine it landed, its cause, and the proofs it sent
  back to their tracks;
- each lemma left as a premise, and who owns it;
- what kept going wrong while it worked.

## The contract

No session owns the contract. `explore/engine-model` is the contract:
`Engine.v`, `EngineStatements.v`, `fixpoint/Information.v` and the
statements of the verbs' files change only by a fix of the engine, above.
After each merge, read the re-prove list of `README.md`: a proof of your
row there is yours again. Once every statement is proved, one session
takes the premises the tracks added, in one pass.

## When the proving stops

When every statement `NECESSARY.md` lists is proved on
`explore/engine-model`, closed under the global context, and the search
passes. A build or a search that takes more than a minute is a finding,
not a wait (`../../CLAUDE.md`).
