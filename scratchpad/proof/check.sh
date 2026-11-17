#!/bin/sh
# Builds every file of the model in order. Each takes a second or two.
set -e
cd "$(dirname "$0")"
for file in Model.v Coverage.v Guarantees.v Exact.v Reuse.v Cost.v Designs.v Waiting.v Joins.v Bounds.v Laws.v Declares.v Parts.v Persist.v Headline.v Cutoff.v Canonical.v Wakes.v Effects.v Monotone.v Assumptions.v; do
  [ -f "$file" ] || continue
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file"
done
