#!/bin/sh
# Builds the catalogue's files in seconds. The design's files it imports
# are taken as last committed, copied into build/ and built there, so
# that a build here never races an edit or a build in the model's
# directory.
set -e
cd "$(dirname "$0")"
model="Model Coverage Guarantees Exact Design DBounds DCore Wakes DSimulate DCoverage DExact DPuts DNeeded DReuse"
coqc() { opam exec --switch=luminus-model -- coqc "$@"; }
rm -rf build && mkdir -p build
for file in $model; do git show "HEAD:scratchpad/proof/$file.v" > "build/$file.v"; done
(cd build && for file in $model; do coqc -Q . Proof "$file.v"; done)
for file in Library Context Remembering Improving TakingBack Refinement Waking Choosing Walks Evidence Limits Reporting Computing Assumptions; do
  [ -f "$file.v" ] || continue
  coqc -w -overriding-logical-loadpath -Q . Catalogue -Q build Proof "$file.v"
done
