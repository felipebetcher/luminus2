#!/bin/sh
# Builds the catalogue's files in seconds. The design's files it imports
# are taken as of the commit named here, copied into build/ and built
# there: every count this directory reports stands on that commit, and
# it moves forward only on purpose.
set -e
cd "$(dirname "$0")"
design=8b11b8bc
echo "design as of $design"
model="Design DBounds DCore Wakes DSimulate DCoverage DExact DPuts DNeeded DCutoff DReuse Records"
coqc() { opam exec --switch=luminus-model -- coqc "$@"; }
rm -rf build && mkdir -p build
for file in $model; do git show "$design:scratchpad/proof/$file.v" > "build/$file.v"; done
(cd build && for file in $model; do coqc -Q . Proof "$file.v"; done)
for file in Library Context Remembering Improving TakingBack Refinement Waking Choosing Walks Evidence Limits Reporting Computing Assumptions; do
  [ -f "$file.v" ] || continue
  coqc -w -overriding-logical-loadpath -Q . Catalogue -Q build Proof "$file.v"
done
