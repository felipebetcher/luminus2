#!/bin/sh
# Builds every file of the model in order. Each takes a second or two.
set -e
cd "$(dirname "$0")"
for file in store.v reuse.v Model.v Coverage.v Guarantees.v Exact.v Assumptions.v; do
  [ -f "$file" ] || continue
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file"
done
