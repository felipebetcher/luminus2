#!/bin/sh
# Builds this directory against the design as of the commit named here,
# in a directory of its own that is removed after, so nothing is left
# beside the sources. It moves forward only on purpose. Each file takes a
# second or two; the last prints what every theorem rests on.
set -e
here="$(cd "$(dirname "$0")" && pwd)"
design=e5ab5325
echo "design as of $design"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
for model in Wakes Records Design DCore DSimulate; do
  git -C "$here" show "$design:scratchpad/proof/$model.v" > "$build/$model.v"
done
cp "$here"/*.v "$build/"
cd "$build"
for file in Wakes Records Design DCore DSimulate Order Verdict Optimism Determinism Threads Cells Frozen Kernel Change Index Reports Locality Ends Assumptions; do
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file.v"
done
