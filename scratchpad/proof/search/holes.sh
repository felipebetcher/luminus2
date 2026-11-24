#!/bin/sh
# Extracts Engine.v as it stands in the tree, with the checks of its
# statements (Checks.v), builds holes.ml against it in a directory of its
# own, and runs it: ./holes.sh [PREFIX].
set -e
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
mkdir "$build/fixpoint"
cp "$here/../Engine.v" "$here/../EngineStatements.v" "$here/Checks.v" "$here/EngineExtract.v" "$here/holes.ml" "$build/"
cp "$here/../fixpoint/Information.v" "$build/fixpoint/"
cd "$build"
for f in Engine.v EngineStatements.v fixpoint/Information.v Checks.v; do
  opam exec --switch=luminus-model -- coqc -Q . Proof "$f"
done
opam exec --switch=luminus-model -- coqc -Q . Proof EngineExtract.v > /dev/null 2>&1
opam exec --switch=luminus-model -- ocamlfind ocamlopt -O2 -o holes engine.mli engine.ml holes.ml 2>/dev/null \
  || opam exec --switch=luminus-model -- ocamlfind ocamlopt -o holes engine.mli engine.ml holes.ml
./holes "$@"
