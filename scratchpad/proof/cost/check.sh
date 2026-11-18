#!/bin/sh
# Builds the files of this directory against the design at 16320a3f, in a
# directory of its own that is removed after, so nothing is left beside
# the sources. Of the model one level up they read Design.v, Lower.v and
# DCost.v. Each file takes a few seconds.
set -e
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
for model in Design.v DCore.v Lower.v DCost.v; do
  git -C "$here" show "16320a3f:scratchpad/proof/$model" > "$build/$model"
done
cp "$here"/*.v "$build/"
cd "$build"
for file in Design.v DCore.v Lower.v DCost.v Count.v Sorting.v Frame.v Axioms.v; do
  [ -f "$file" ] || continue
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file"
done
