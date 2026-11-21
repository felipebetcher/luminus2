#!/bin/sh
# Extracts the design's evaluator from the head of the branch, builds the
# search and the comparison of designs in a directory of its own, and
# runs one.
#   ./run.sh SIZE SMALL CHECKS   the search: programs up to SIZE, rules
#                                beside them up to SMALL, CHECKS one of
#                                all, pmono, pexact, blocks, wake
#   ./run.sh compare SIZE SMALL  the designs A, B and C compared: block 0
#                                up to SIZE, block 1 up to SMALL
#   ./run.sh wide ARGS           the design against the machine, in every
#                                order, over the wider alphabet (wide.ml)
#   ./run.sh asks ARGS           `Asks` as the engine runs it against its
#                                derived form, in every order (asks.ml)
set -e
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
"$here/extract.sh" "$build"
cp "$here"/codes.ml "$here"/lang.ml "$here"/main.ml "$here"/designs.ml "$here"/compare.ml "$here"/wide.ml "$here"/asks.ml "$build/"
cd "$build"
if [ "$1" = asks ]; then
  shift
  opam exec --switch=luminus-model -- ocamlfind ocamlopt -O2 -package unix -linkpkg -o asks codes.ml engine.mli engine.ml lang.ml designs.ml asks.ml 2>/dev/null \
    || opam exec --switch=luminus-model -- ocamlfind ocamlopt -package unix -linkpkg -o asks codes.ml engine.mli engine.ml lang.ml designs.ml asks.ml
  ./asks "$@"
elif [ "$1" = wide ]; then
  shift
  opam exec --switch=luminus-model -- ocamlfind ocamlopt -O2 -package unix -linkpkg -o wide codes.ml engine.mli engine.ml lang.ml designs.ml wide.ml 2>/dev/null \
    || opam exec --switch=luminus-model -- ocamlfind ocamlopt -package unix -linkpkg -o wide codes.ml engine.mli engine.ml lang.ml designs.ml wide.ml
  ./wide "$@"
elif [ "$1" = compare ]; then
  opam exec --switch=luminus-model -- ocamlfind ocamlopt -O2 -o compare codes.ml engine.mli engine.ml lang.ml designs.ml compare.ml 2>/dev/null \
    || opam exec --switch=luminus-model -- ocamlfind ocamlopt -o compare codes.ml engine.mli engine.ml lang.ml designs.ml compare.ml
  ./compare "${2:-3}" "${3:-2}"
else
  opam exec --switch=luminus-model -- ocamlfind ocamlopt -O2 -o search codes.ml engine.mli engine.ml lang.ml main.ml 2>/dev/null \
    || opam exec --switch=luminus-model -- ocamlfind ocamlopt -o search codes.ml engine.mli engine.ml lang.ml main.ml
  ./search "${1:-3}" "${2:-2}" "${3:-all}"
fi
