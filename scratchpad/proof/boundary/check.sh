#!/bin/sh
# Builds the boundary's files in seconds. The design's files it imports
# are taken as of the commit named here, copied into build/ with the
# catalogue's Library.v, and built there: every count this directory
# reports stands on that commit, and it moves forward only on purpose.
set -e
cd "$(dirname "$0")"
design=6464fbb0
echo "design as of $design"
model="Design DBounds DCore Wakes DSimulate DCoverage DNeeded DReuse"
coqc() { opam exec --switch=luminus-model -- coqc "$@"; }
rm -rf build && mkdir -p build
for file in $model; do git show "$design:scratchpad/proof/$file.v" > "build/$file.v"; done
cp ../catalogue/Library.v build/
(cd build && for file in $model Library; do coqc -Q . Proof "$file.v"; done)
# The variant where one waking keeps every refusal it meets.
mkdir -p build/union
git show "$design:scratchpad/proof/Design.v" | perl -0pe 's/Gives \(Refused \(Nat\.min d e\)\)/Gives (Refused (Nat.lor d e))/' > build/union/Design.v
git show "$design:scratchpad/proof/DBounds.v" > build/union/DBounds.v
cp ../catalogue/Library.v build/union/
(cd build/union && for file in Design DBounds Library; do coqc -Q . Proof "$file.v"; done)
coqc -w -overriding-logical-loadpath -Q build/union Proof DiagnosticsUnion.v
for file in Intake Leaving Diagnostics Inputs Assumptions; do
  [ -f "$file.v" ] || continue
  coqc -w -overriding-logical-loadpath -Q . Boundary -Q build Proof "$file.v"
done
