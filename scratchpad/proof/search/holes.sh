#!/bin/sh
# Extracts Engine.v as it stands in the tree, with the checks of its
# statements (Checks.v), builds holes.ml against it in a directory of its
# own, and runs it: ./holes.sh [PREFIX].
set -e
here="$(cd "$(dirname "$0")" && pwd)"
REFERENCE="${REFERENCE:-$(cd "$here/../../../compiler/crates/luminus_machine/tests/reference" && pwd)}"
export REFERENCE
# A whole run that writes the model writes all of it: no file is left of
# a program that is gone.
if [ "$MODEL" = 1 ] && [ $# -eq 0 ]; then rm -rf "$REFERENCE/model"; fi
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
mkdir "$build/fixpoint"
cp "$here/../Engine.v" "$here/../EngineStatements.v" "$here/Checks.v" "$here/EngineExtract.v" "$here/holes.ml" "$here/run.ml" "$build/"
for c in "$here"/checks_*.ml; do [ -e "$c" ] && cp "$c" "$build/"; done
cp "$here/../fixpoint/Information.v" "$build/fixpoint/"
cp "$here/../NECESSARY.md" "$build/"
cd "$build"
for f in Engine.v EngineStatements.v fixpoint/Information.v Checks.v; do
  opam exec --switch=luminus-model -- coqc -Q . Proof "$f"
done
opam exec --switch=luminus-model -- coqc -Q . Proof EngineExtract.v > /dev/null 2>&1
sources="engine.mli engine.ml holes.ml $( (ls checks_*.ml 2>/dev/null || true) | tr '\n' ' ') run.ml"
opam exec --switch=luminus-model -- ocamlfind ocamlopt -O2 -o holes $sources 2>/dev/null \
  || opam exec --switch=luminus-model -- ocamlfind ocamlopt -o holes $sources
./holes "$@"
