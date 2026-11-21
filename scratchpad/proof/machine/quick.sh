#!/bin/sh
# The check after every change to Machine.v, in under a minute: the
# catalogue (check.sh), then the search's quick check (../search/wide.ml,
# `quick`): every witness found so far as a named program in every order,
# each family of the sweeps cut to its share, and a random search with a
# fixed seed. Prints the time of each part; a part over its share is the
# finding. SEED and DRAWS choose another random search.
set -e
here="$(cd "$(dirname "$0")" && pwd)"
start=$(date +%s)
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
"$here/../search/extract.sh" "$build"
cp "$here"/../search/codes.ml "$here"/../search/lang.ml "$here"/../search/designs.ml "$here"/../search/wide.ml "$build/"
(cd "$build" && opam exec --switch=luminus-model -- ocamlfind ocamlopt -O2 -package unix -linkpkg -o wide \
   codes.ml engine.mli engine.ml lang.ml designs.ml wide.ml > build.out 2>&1) || { cat "$build/build.out"; exit 1; }
echo "built in $(( $(date +%s) - start )) s"
t=$(date +%s)
"$here/check.sh" > "$build/catalogue.out" 2>&1
python3 "$here/summary.py" < "$build/catalogue.out"
echo "catalogue in $(( $(date +%s) - t )) s"
(cd "$build" && ./wide quick) | tee "$build/quick.out"
echo "in all $(( $(date +%s) - start )) s"
! grep -q "FAILED" "$build/quick.out"
