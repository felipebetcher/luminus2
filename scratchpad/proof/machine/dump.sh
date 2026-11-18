#!/bin/sh
# Writes the corpus the Rust machine is compared against: each system of
# the search's quick check (../search/wide.ml, `quick`) whose every order
# ends alike, with how it ends (wide.ml, `dump`). Run it again after any
# change to Machine.v.
set -e
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
"$here/../search/extract.sh" "$build"
cp "$here"/../search/codes.ml "$here"/../search/lang.ml "$here"/../search/designs.ml "$here"/../search/wide.ml "$build/"
(cd "$build" && opam exec --switch=luminus-model -- ocamlfind ocamlopt -O2 -package unix -linkpkg -o wide \
   codes.ml engine.mli engine.ml lang.ml designs.ml wide.ml)
mkdir -p "$here/../../../compiler/crates/luminus_machine/tests/corpus"
(cd "$build" && ./wide dump "$here/../../../compiler/crates/luminus_machine/tests/corpus/quick.txt") | tail -12
