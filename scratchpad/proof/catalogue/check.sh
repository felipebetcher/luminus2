#!/bin/sh
# Builds the catalogue's files in seconds. The design's files it imports
# are taken as of the commit named here, copied into build/ and built
# there: every count this directory reports stands on that commit, and
# it moves forward only on purpose.
set -e
cd "$(dirname "$0")"
design=71d2a69d
echo "design as of $design"
model="Design DCore DSimulate DCoverage DExact DCutoff DNeeded DReuse DBounds Wakes DPuts Records"
coqc() { opam exec --switch=luminus-model -- coqc "$@"; }
rm -rf build && mkdir -p build
for file in $model; do git show "$design:scratchpad/proof/$file.v" > "build/$file.v"; done
(cd build && for file in $model; do coqc -Q . Proof "$file.v"; done)
# Two rules as they were before, each the counterexample for the rule
# the design keeps: an attempt taken back (AttemptUndone.v), and a
# refusal that waited on its own holes (Forever.v).
for variant in undone forever; do
  mkdir -p "build/$variant"
  for file in Design DBounds; do
    git show "$design:scratchpad/proof/$file.v" | python3 variant.py "$variant" "$file" > "build/$variant/$file.v"
  done
  cp Library.v "build/$variant/"
  (cd "build/$variant" && for file in Design DBounds Library; do coqc -Q . Proof "$file.v"; done)
done
coqc -w -overriding-logical-loadpath -Q build/undone Proof AttemptUndone.v
coqc -w -overriding-logical-loadpath -Q build/forever Proof Forever.v
for file in Library Context Remembering Improving TakingBack Refinement Waking Choosing Walks Evidence Limits Reporting Computing Orders Assumptions; do
  [ -f "$file.v" ] || continue
  coqc -w -overriding-logical-loadpath -Q . Catalogue -Q build Proof "$file.v"
done
