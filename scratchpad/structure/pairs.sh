#!/bin/sh
# Every meeting of one folder of `tests/`, compared with the failures
# `main` has there.
#
#   scratchpad/structure/pairs.sh matching          compare
#   scratchpad/structure/pairs.sh matching write    write the failures again
#
# The failures of `main` are in `pairs/<folder>.txt`, one on a line. A
# commit that moves them writes the file again. No run of `main` is made
# to compare with: the file is what `main` says.
#
# matching 45 s, tokens 3 min, memory 4.5 min. The run leaves out
# `an_address_moved_back_to_its_own_number.lus` (`except=`), whose
# meetings cost 50 to 100 s each (`failing.md`, The cost of a check with
# no shortcut) and none of which fails: with it, memory takes 10 min.
set -eu
folder=$1
here=$(cd "$(dirname "$0")" && pwd)
held="$here/pairs/$folder.txt"
cd "$here/../../compiler"
now=$(mktemp)
trap 'rm -f "$now"' EXIT
CARGO_BUILD_JOBS=4 cargo test -q -j 4 -p luminus_cli --test programs -- \
    "$folder/" pairs=all except=an_address_moved_back_to_its_own_number \
    2>&1 | grep '^FAILED' | sort > "$now" || true
if [ "${2:-}" = write ]; then
    cp "$now" "$held"
    echo "$folder: $(wc -l < "$held" | tr -d ' ') failures written"
elif diff "$held" "$now" > /dev/null; then
    echo "$folder: the same $(wc -l < "$held" | tr -d ' ') failures as main"
else
    echo "$folder: differs from main (< main, > now)"
    diff "$held" "$now" || true
    exit 1
fi
