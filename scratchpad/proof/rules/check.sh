#!/bin/sh
# Builds the files of this directory against the model one level up, as
# last committed (the model may be in the middle of a change), in a
# directory of its own that is removed after, so nothing is left beside
# the sources. Each file takes a second or two.
set -e
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
for model in Model.v Laws.v Design.v DCore.v DSimulate.v; do
  git -C "$here" show "HEAD:./../$model" > "$build/$model"
done
cp "$here"/*.v "$build/"
cd "$build"
for file in Model.v Laws.v Design.v DCore.v DSimulate.v Runs.v Features.v Listing.v Readers.v Handing.v Trying.v Form.v Restriction.v Relaxation.v DTwo.v DRules.v DRelax.v; do
  [ -f "$file" ] || continue
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file"
done
# DRestrict.v is proved over Design.v as it was before an attempt kept a
# floor of the checks kept (6464fbb0), with the relaxation's definitions
# of that time (c2dc4320); it is built apart, against those.
pinned="$(mktemp -d)"
trap 'rm -rf "$build" "$pinned"' EXIT
for model in Design.v DCore.v; do
  git -C "$here" show "6464fbb0:./../$model" > "$pinned/$model"
done
git -C "$here" show "c2dc4320:./DRelax.v" > "$pinned/DRelax.v"
cp "$here/DRestrict.v" "$pinned/"
cd "$pinned"
for file in Design.v DCore.v DRelax.v DRestrict.v; do
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file"
done
echo 'Require Import Proof.DRestrict. Print Assumptions restriction_only_refuses_design.' > Pinned.v
opam exec --switch=luminus-model -- coqc -Q . Proof Pinned.v
cd "$build"
opam exec --switch=luminus-model -- coqc -Q . Proof Axioms.v
