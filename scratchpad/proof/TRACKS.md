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
| explanation | `explore/necessary-explanation` | `explains_every_refusal`, `explains_only_refusals`, `sources_commute` |

A statement over every verb may be split by verb, with each verb's case
as a lemma of its own; the track that owns the statement assembles it.

## Landing

A proof lands as soon as `Print Assumptions` says it is closed under the
global context. Merge `origin/explore/engine-model` into the track's
branch, run `sh check.sh`, push the branch, then push it to
`explore/engine-model`. The pre-push hook builds first. A push refused
because another track landed first: merge again and push again.

## A lemma another track owns

Look it up first (`sh lemmas.sh`). If it is not proved yet, take it as a
premise of your proof, prove the rest, and land. When its owner lands
it, put it in place of the premise. A track never waits for a lemma.

## A statement that is false

First show it on the search: a state it reaches, or a check that fails.
A counterexample only on a state no run reaches is a premise missing.

- **A premise missing, which holds on every state the search reaches.**
  Add the premise's check to the search and run it. If it holds, prove
  the statement with the premise as `name_given`, write the finding, and
  go on. Nothing else is affected: the contract takes these premises
  once the tracks are done.
- **Anything else: the engine is wrong.** This is what the set exists to
  find. Write the finding, land the counterexample, and end your turn
  with the report at once, saying it changes the engine. The owner of
  the contract revises the engine, and you are told what changed before
  you go on.

## A proof that is stuck while the statement holds

When two ways of proving it have failed, name the lemma that is the hard
part, prove the statement from it as a premise, land that, and say so in
the report. Another session then takes the lemma, and the track goes on
with its list.

## The report

A track ends its turn with a report when its list is done, when a
finding changes the engine, or when a lemma is left to another session.
The report gives:
- each statement proved, and the commit that landed it;
- each finding, its file, and whether it changes the engine;
- each lemma left as a premise, and who owns it;
- what kept going wrong while it worked.

## The owner of the contract

The session that made revision 6 owns `Engine.v`, `EngineStatements.v`,
`fixpoint/Information.v` and the statements of the verbs' files; no track
edits them. On a finding that changes the engine it revises, runs the
search, tags `engine-model-contract-7` (and so on), and names the
statements that read a changed step. Those tracks merge the tag and check
again; the others go on. Once every statement is proved, it takes the
premises the tracks added, in one pass.

## When the proving stops

When every statement `NECESSARY.md` lists is proved on
`explore/engine-model`, closed under the global context, and the search
passes. A build or a search that takes more than a minute is a finding,
not a wait (`../../CLAUDE.md`).
