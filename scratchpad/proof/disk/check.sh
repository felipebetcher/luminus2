#!/bin/sh
# Builds the disk's files in seconds. The design's files they import are
# taken as of the commit named here, copied into build/ and built there:
# every count this directory reports stands on that commit, and it moves
# forward only on purpose.
set -e
cd "$(dirname "$0")"
design=bb532b42
echo "design as of $design"
model="Records Persist Cutoff"
coqc() { opam exec --switch=luminus-model -- coqc "$@"; }
rm -rf build && mkdir -p build
for file in $model; do git show "$design:scratchpad/proof/$file.v" > "build/$file.v"; done
(cd build && for file in $model; do coqc -Q . Proof "$file.v"; done)
for file in Fingerprint OnDisk Forgetting Trust Together Assumptions; do
  [ -f "$file.v" ] || continue
  coqc -w -overriding-logical-loadpath -Q . Disk -Q build Proof "$file.v"
done
