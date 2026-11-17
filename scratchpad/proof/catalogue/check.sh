#!/bin/sh
# Builds the catalogue's files in seconds. The model's files it imports
# are copied into build/ and built there, so that a build here never
# races one in the model's directory.
set -e
cd "$(dirname "$0")"
model="Model Coverage Guarantees Exact Reuse Bounds Waiting Designs"
coqc() { opam exec --switch=luminus-model -- coqc "$@"; }
mkdir -p build
for file in $model; do cp "../$file.v" build/; done
(cd build && for file in $model; do coqc -Q . Proof "$file.v"; done)
for file in Library Context Remembering Improving TakingBack Refinement Waking Choosing Walks Evidence Limits Sharing Reporting Computing Nets Refusals Assumptions; do
  [ -f "$file.v" ] || continue
  coqc -w -overriding-logical-loadpath -Q . Catalogue -Q build Proof "$file.v"
done
