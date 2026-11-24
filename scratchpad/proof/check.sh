#!/bin/sh
# Builds every file of the model, at the root and under fixpoint/, in the
# order their imports give (`rocq dep -sort`). Each takes a second or two.
set -e
cd "$(dirname "$0")"
files=$(opam exec --switch=luminus-model -- rocq dep -sort -Q . Proof ./*.v fixpoint/*.v fixpoint/lemmas/*.v)
for file in $files; do
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file"
done
