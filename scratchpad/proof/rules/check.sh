#!/bin/sh
# Builds the files of this directory against the model one level up, as
# last committed (the model may be in the middle of a change), in a
# directory of its own that is removed after, so nothing is left beside
# the sources. Each file takes a second or two.
set -e
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
for model in Model.v Laws.v Wakes.v Design.v DCore.v DSimulate.v DPersists.v; do
  git -C "$here" show "HEAD:./../$model" > "$build/$model"
done
cp "$here"/*.v "$build/"
cd "$build"
for file in Model.v Laws.v Wakes.v Design.v DCore.v DSimulate.v DPersists.v Lists.v Runs.v Features.v Listing.v Readers.v Handing.v Trying.v Form.v Restriction.v Relaxation.v Settled.v DTwo.v DRules.v Searching.v Stages.v; do
  [ -f "$file" ] || continue
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file"
done
# DRelax.v and DRestrict.v are proved over Design.v before a refusal
# settled (845efcf1): they are built apart, against that version.
pinned="$(mktemp -d)"
trap 'rm -rf "$build" "$pinned"' EXIT
for model in Design.v DCore.v; do
  git -C "$here" show "845efcf1:./../$model" > "$pinned/$model"
done
cp "$here/DRelax.v" "$here/DRestrict.v" "$pinned/"
cd "$pinned"
for file in Design.v DCore.v DRelax.v DRestrict.v; do
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file"
done
printf '%s\n' 'From Proof Require Import DRelax DRestrict.' \
  'Print Assumptions relaxation_only_admits_design.' 'Print Assumptions restriction_only_refuses_design.' > Pinned.v
opam exec --switch=luminus-model -- coqc -Q . Proof Pinned.v
cd "$build"
opam exec --switch=luminus-model -- coqc -Q . Proof Axioms.v
