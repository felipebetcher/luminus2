#!/bin/sh
# Builds what a change reaches and stops at the first file that fails: a
# file of the model (every .v at the root and under fixpoint/ and
# necessary/, found here,
# so a new file needs no entry), and the search's checks with the proof
# that each is its statement (search/Checks.v, search/Reflection.v), whose
# .vo is missing or older than its .v or than the .vo of anything it
# imports, directly or not.
# `rocq makefile` writes Makefile.proof, Makefile.proof.conf and
# .Makefile.proof.d from the files found, on each run; git ignores them.
set -e
cd "$(dirname "$0")"
in_switch() { opam exec --switch=luminus-model -- "$@"; }

files=$(ls ./*.v; find fixpoint necessary -name '*.v' | sort; echo search/Checks.v search/Reflection.v)

# A "/" then two spaces or more is what a "/\" at a line end leaves where a
# script ate the "\" and the line break (README, "Building").
damaged=$(grep -nE '/ {2,}[^ ]' $files || true)
if [ -n "$damaged" ]; then
  echo "check.sh: a /\\ lost its backslash and its line break, here:" >&2
  echo "$damaged" >&2
  exit 1
fi

in_switch rocq makefile -Q . Proof -o Makefile.proof $files >/dev/null
log=$(mktemp)
trap 'rm -f "$log"' EXIT
if in_switch make -f Makefile.proof >"$log" 2>&1; then
  cat "$log"
else
  cat "$log" >&2
  echo "check.sh: does not build: $(sed -n 's/^make\[[0-9]*\]: \*\*\* \[\(.*\)\.vo\].*/\1.v/p' "$log" | head -1)" >&2
  exit 1
fi
