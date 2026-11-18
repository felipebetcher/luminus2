#!/bin/sh
# Builds the files of this directory against the model one level up, as
# last committed (the model may be in the middle of a change), in a
# directory of its own that is removed after, so nothing is left beside
# the sources. Each file takes a second or two.
set -e
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
for model in Model.v Laws.v Design.v DCore.v DSimulate.v; do
  git -C "$here" show "HEAD:./../$model" > "$build/$model"
done
cp "$here"/*.v "$build/"
cd "$build"
for file in Model.v Laws.v Design.v DCore.v DSimulate.v Runs.v Features.v Listing.v Readers.v Handing.v Trying.v Form.v Restriction.v Relaxation.v DTwo.v DRules.v DRelax.v DRestrict.v; do
  [ -f "$file" ] || continue
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file"
done
cd "$build"
opam exec --switch=luminus-model -- coqc -Q . Proof Axioms.v
