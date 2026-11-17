#!/bin/sh
# Builds the catalogue's files in seconds. The model's files it imports
# are copied into build/ and built there, so that a build here never
# races one in the model's directory.
set -e
cd "$(dirname "$0")"
model="Model Coverage Guarantees Exact Reuse Bounds Waiting Designs"
coqc() { opam exec --switch=luminus-model -- coqc "$@"; }
mkdir -p build
for file in $model; do cp "../$file.v" build/; done
(cd build && for file in $model; do coqc -Q . Proof "$file.v"; done)
# The variant where a refusal carries a reason: the model and its
# evaluator with these substitutions, and nothing else.
perl -0pe '
  s/\| Wrong \|/| Wrong (why : nat) |/;
  s/(Inductive result :=[^\n]*\n)/$1\nDefinition no_entry := 0.\nDefinition tell_refused := 1.\nDefinition put_refused := 2.\nDefinition asks_itself := 3.\n/;
  s/\| None => Wrong end\./| None => Wrong no_entry end./;
  s/run s \(k Wrong\) r2 s2 -> run s \(Tell/run s (k (Wrong tell_refused)) r2 s2 -> run s (Tell/;
  s/run s \(k Wrong\) r2 s2 -> run s \(Put/run s (k (Wrong put_refused)) r2 s2 -> run s (Put/;
  s/asked s \(Ruled q\) Wrong s\./asked s (Ruled q) (Wrong asks_itself) s./;
' ../Model.v > build/RefusalModel.v
perl -0pe '
  s/Require Import Model\./Require Import RefusalModel./;
  s/then eval n s \(k Wrong\)/then eval n s (k (Wrong asks_itself))/;
  s/\| None => eval n s \(k Wrong\)\n(\s*end\n\s*\| Put)/| None => eval n s (k (Wrong tell_refused))\n$1/;
  s/\| None => eval n s \(k Wrong\)/| None => eval n s (k (Wrong put_refused))/;
  s/if catches then eval n s \(k Wrong\)/if catches then eval n s (k (Wrong 4))/;
' ../Bounds.v > build/RefusalBounds.v
(cd build && coqc -Q . Proof RefusalModel.v && coqc -Q . Proof RefusalBounds.v)
for file in Library Context Remembering Improving TakingBack Refinement Waking Choosing Walks Evidence Limits Sharing Reporting Computing Nets Refusals Assumptions; do
  [ -f "$file.v" ] || continue
  coqc -w -overriding-logical-loadpath -Q . Catalogue -Q build Proof "$file.v"
done
