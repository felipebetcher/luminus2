#!/bin/sh
# Builds the files of this directory in a directory of its own that is
# removed after, so nothing is left beside the sources. Of the model one
# level up they read only `Canonical.v`, as last committed. Each file
# takes a few seconds.
set -e
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
git -C "$here" show "HEAD:./../Canonical.v" > "$build/Canonical.v"
cp "$here"/*.v "$build/"
cd "$build"
for file in Canonical.v Terms.v Least.v Shape.v Own.v Forms.v Kept.v Steps.v Axioms.v; do
  [ -f "$file" ] || continue
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file"
done
