#!/bin/sh
# Checks each program of remaining/ (made by rebuild.py) with the prints of
# prints.patch applied to the compiler and built, three
# at a time, each trace beside its program.
L=$(cd ../../../compiler && pwd)/target/debug/luminus
LIB=$(cd ../../../library && pwd)
cd remaining
ls *.lus | xargs -P 3 -n 1 sh -c 'ONE_ACCOUNT=1 '"$L"' check --root std='"$LIB"' "$0" > "$0.trace" 2>&1'
