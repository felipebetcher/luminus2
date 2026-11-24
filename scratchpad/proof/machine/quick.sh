#!/bin/sh
# The check after every change to Machine.v: the catalogue (check.sh),
# then the search's quick check (../search/wide.ml, `quick`): every
# witness found so far as a named program in every order, each family of
# the sweeps cut to its share, and a random search with a fixed seed.
# Prints what each part counted, states and pairs against its share, and
# the machines stepped and the fingerprints taken; a part over its share
# fails, and is the finding. SEED and DRAWS choose another random search.
set -e
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
"$here/../search/extract.sh" "$build"
cp "$here"/../search/codes.ml "$here"/../search/lang.ml "$here"/../search/designs.ml "$here"/../search/wide.ml "$build/"
(cd "$build" && opam exec --switch=luminus-model -- ocamlfind ocamlopt -O2 -package unix -linkpkg -o wide \
   codes.ml engine.mli engine.ml lang.ml designs.ml wide.ml > build.out 2>&1) || { cat "$build/build.out"; exit 1; }
"$here/check.sh" > "$build/catalogue.out" 2>&1
python3 "$here/summary.py" < "$build/catalogue.out"
(cd "$build" && ./wide quick) | tee "$build/quick.out"
! grep -q "FAILED" "$build/quick.out"
