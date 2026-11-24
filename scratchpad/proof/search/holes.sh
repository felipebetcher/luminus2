#!/bin/sh
# Extracts Engine.v as it stands in the tree, builds holes.ml against it
# in a directory of its own, and runs it: ./holes.sh [PREFIX].
set -e
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cp "$here/../Engine.v" "$here/../EngineStatements.v" "$here/EngineExtract.v" "$here/holes.ml" "$build/"
cd "$build"
opam exec --switch=luminus-model -- coqc -Q . Proof Engine.v
opam exec --switch=luminus-model -- coqc -Q . Proof EngineStatements.v
opam exec --switch=luminus-model -- coqc -Q . Proof EngineExtract.v > /dev/null 2>&1
opam exec --switch=luminus-model -- ocamlfind ocamlopt -O2 -o holes engine.mli engine.ml holes.ml 2>/dev/null \
  || opam exec --switch=luminus-model -- ocamlfind ocamlopt -o holes engine.mli engine.ml holes.ml
./holes "$@"
