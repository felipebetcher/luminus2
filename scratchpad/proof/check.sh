#!/bin/sh
# Builds every file of the model in order. Each takes a second or two.
set -e
cd "$(dirname "$0")"
for file in Model.v Design.v DCore.v DPersists.v DSimulate.v DCutoff.v DCoverage.v DExact.v DNeeded.v DHeadline.v DNet.v DPuts.v \
            DBounds.v DForced.v DReuse.v DWork.v DEffects.v DDerived.v DAttempt.v Records.v Lower.v DCost.v Cutoff.v Canonical.v Persist.v \
            Waiting.v Wakes.v Monotone.v Joins.v Laws.v Declares.v Parts.v Assumptions.v; do
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file"
done
