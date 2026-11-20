#!/bin/sh
# Builds the files of this directory against the model one level up, as
# committed at the design every directory is ported to, in a directory of
# its own that is removed after, so nothing is left beside the sources.
# Each file takes a second or two.
set -e
design=fba201fd
machine=7868bd04
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
for model in Model.v Laws.v Wakes.v Design.v DCore.v DSimulate.v; do
  git -C "$here" show "$design:./../$model" > "$build/$model"
done
git -C "$here" show "$machine:./../Machine.v" > "$build/Machine.v"
cp "$here"/*.v "$build/"
cd "$build"
for file in Model.v Laws.v Wakes.v Design.v DCore.v DSimulate.v Lists.v Runs.v Features.v Listing.v Readers.v Handing.v Trying.v Form.v Restriction.v Relaxation.v Settled.v Stages.v Reached.v DRules.v Guarded.v Trials.v Persistence.v Fragment.v Machine.v Invariants.v Independence.v Alike.v Respect.v Memory.v Preserved.v Unrounded.v Tiling.v Diamond.v DiamondTasks.v DiamondGroups.v DiamondRounds.v Closing.v Grows.v Axioms.v; do
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file"
done
