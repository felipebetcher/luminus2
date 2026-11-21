#!/bin/sh
# Builds protocol.ml in a directory of its own, removed after, and runs it.
#   ./run.sh named                 the systems written by hand
#   ./run.sh SEED COUNT [nested]   COUNT systems drawn from SEED
#   ./run.sh faults SEED COUNT     where a fault follows the order
# VARIANT, WORKERS and CAP as protocol.ml says.
set -e
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cp "$here/protocol.ml" "$build/"
cd "$build"
opam exec --switch=luminus-model -- ocamlfind ocamlopt -O3 -package unix -linkpkg -o protocol protocol.ml 2>/dev/null \
  || opam exec --switch=luminus-model -- ocamlfind ocamlopt -package unix -linkpkg -o protocol protocol.ml
./protocol "$@"
