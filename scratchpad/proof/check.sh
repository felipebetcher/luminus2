#!/bin/sh
# Builds every file of the model in order. Each takes a second or two.
set -e
cd "$(dirname "$0")"
for file in Model.v Design.v DCore.v DPersists.v DSimulate.v DCutoff.v DKey.v DBlocks.v DOnce.v DWaiting.v DCoverage.v DExact.v DNeeded.v DHeadline.v DNet.v DPuts.v \
            DBounds.v DChoosing.v DKept.v DUnique.v DFresh.v DFreshInstance.v DForced.v DReuse.v DMemory.v DWork.v DEffects.v Records.v Lower.v DCost.v Cutoff.v Canonical.v Persist.v \
            Waiting.v Wakes.v Monotone.v Joins.v Observations.v Laws.v Declares.v Parts.v Assumptions.v \
            Engine.v EngineStatements.v EngineLayer1.v Necessity.v; do
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file"
done
