#!/bin/sh
# Extracts the design's evaluator, as committed at the head of the branch,
# to engine.ml and engine.mli in the directory given, with a step counted
# at each call of the evaluator.
set -e
here="$(cd "$(dirname "$0")" && pwd)"
out="$1"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
for model in Design.v DBounds.v; do
  git -C "$here" show "HEAD:scratchpad/proof/$model" > "$build/$model"
done
cp "$here/Extract.v" "$here/../Machine.v" "$build/"
cd "$build"
for file in Design.v DBounds.v Machine.v Extract.v; do
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file" > /dev/null 2>&1
done
sed -i.bak 's/^let rec go improve final cells_of rule declare catches n t s =$/let rec go improve final cells_of rule declare catches n t s = Codes.tick ();/' engine.ml
grep -q "Codes.tick" engine.ml
cp engine.ml engine.mli "$out/"
