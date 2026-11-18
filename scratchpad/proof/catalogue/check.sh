#!/bin/sh
# Builds the catalogue's files in seconds. The design's files it imports
# are taken as of the commit named here, copied into build/ and built
# there: every count this directory reports stands on that commit, and
# it moves forward only on purpose.
set -e
cd "$(dirname "$0")"
design=5d8cb4f0
echo "design as of $design"
model="Design DBounds DCore Wakes DSimulate DCoverage DExact DPuts DNeeded DCutoff DReuse Records"
coqc() { opam exec --switch=luminus-model -- coqc "$@"; }
rm -rf build && mkdir -p build
for file in $model; do git show "$design:scratchpad/proof/$file.v" > "build/$file.v"; done
(cd build && for file in $model; do coqc -Q . Proof "$file.v"; done)
# The rule that took an attempt back, for the counterexample of 6.4.
mkdir -p build/undone
git show "$design:scratchpad/proof/Design.v" | python3 undone_rule.py Design > build/undone/Design.v
git show "$design:scratchpad/proof/DBounds.v" | python3 undone_rule.py DBounds > build/undone/DBounds.v
cp Library.v build/undone/
(cd build/undone && for file in Design DBounds Library; do coqc -Q . Proof "$file.v"; done)
coqc -w -overriding-logical-loadpath -Q build/undone Proof AttemptUndone.v
for file in Library Context Remembering Improving TakingBack Refinement Waking Choosing Walks Evidence Limits Reporting Computing Assumptions; do
  [ -f "$file.v" ] || continue
  coqc -w -overriding-logical-loadpath -Q . Catalogue -Q build Proof "$file.v"
done
