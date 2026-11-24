#!/bin/sh
# Builds every file of the model in order. Each takes a second or two.
set -e
cd "$(dirname "$0")"
for file in Model.v Design.v DCore.v DPersists.v DSimulate.v DCutoff.v DKey.v DBlocks.v DOnce.v DWaiting.v DCoverage.v DExact.v DNeeded.v DHeadline.v DNet.v DPuts.v \
            DBounds.v DChoosing.v DKept.v DUnique.v DFresh.v DFreshInstance.v DForced.v DReuse.v DMemory.v DWork.v DEffects.v Records.v Lower.v DCost.v Cutoff.v Canonical.v Persist.v \
            Waiting.v Wakes.v Monotone.v Joins.v Observations.v Laws.v Declares.v Parts.v Assumptions.v \
            Engine.v EngineStatements.v EngineLayer1.v Necessity.v \
            fixpoint/Information.v fixpoint/lemmas/Foundations.v fixpoint/lemmas/Assembly.v fixpoint/Meeting.v fixpoint/Ends.v fixpoint/lemmas/FoundationsCounterexamples.v \
            fixpoint/lemmas/Reads.v fixpoint/lemmas/Heads.v fixpoint/Ret.v fixpoint/Ask.v fixpoint/Require.v fixpoint/AtLeast.v fixpoint/FinalValue.v \
            fixpoint/HeadOf.v fixpoint/Bound.v fixpoint/MakeHole.v fixpoint/MakeDecided.v fixpoint/Tell.v fixpoint/TellFact.v \
            fixpoint/Decide.v fixpoint/Post.v fixpoint/Attempt.v fixpoint/AtBarrier.v fixpoint/lemmas/TellAndRetCounterexamples.v fixpoint/lemmas/HeadsCounterexamples.v \
            fixpoint/Assembly.v fixpoint/lemmas/AssemblyCounterexamples.v; do
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file"
done
