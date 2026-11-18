#!/bin/sh
# Builds the files of this directory in a directory of its own that is
# removed after, so nothing is left beside the sources. They need nothing
# of the model one level up. Each file takes a few seconds.
set -e
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cp "$here"/*.v "$build/"
cd "$build"
for file in Terms.v Least.v Shape.v Own.v Forms.v Axioms.v; do
  [ -f "$file" ] || continue
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file"
done
