#!/bin/sh
# Builds the files of this directory against the model one level up, in
# directories of their own that are removed after, so nothing is left
# beside the sources. Each file takes a second or two.
#
# Two builds. The rules as committed at `before`, against
# Machine.v as it was before facts read whole: every order theorem of
# that machine, `ends_alike` included. Then the files ported to freezing,
# as they are, against Machine.v at HEAD; DiamondGroups.v and what
# follows it are not ported yet (README.md, "Facts read whole").
set -e
design=fba201fd
before=7868bd04
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
mkdir "$build/before" "$build/now"
for model in Model.v Laws.v Wakes.v Design.v DCore.v DSimulate.v; do
  git -C "$here" show "$design:./../$model" > "$build/before/$model"
  git -C "$here" show "$design:./../$model" > "$build/now/$model"
done
git -C "$here" show "$before:./../Machine.v" > "$build/before/Machine.v"
for file in $(git -C "$here" ls-tree --name-only "$before" . | grep '\.v$'); do
  git -C "$here" show "$before:./$file" > "$build/before/$file"
done
cd "$build/before"
for file in Model.v Laws.v Wakes.v Design.v DCore.v DSimulate.v Lists.v Runs.v Features.v Listing.v Readers.v Handing.v Trying.v Form.v Restriction.v Relaxation.v Settled.v Stages.v Reached.v DRules.v Guarded.v Trials.v Persistence.v Fragment.v Machine.v Invariants.v Independence.v Alike.v Respect.v Memory.v Preserved.v Unrounded.v Tiling.v Diamond.v DiamondTasks.v DiamondGroups.v DiamondRounds.v Closing.v Grows.v Axioms.v; do
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file"
done
git -C "$here" show "HEAD:./../Machine.v" > "$build/now/Machine.v"
cp "$here"/*.v "$build/now/"
cd "$build/now"
for file in Model.v Laws.v Wakes.v Design.v DCore.v DSimulate.v Machine.v Invariants.v Independence.v Alike.v Respect.v Memory.v Preserved.v Unrounded.v Tiling.v Diamond.v DiamondTasks.v; do
  opam exec --switch=luminus-model -- coqc -Q . Proof "$file"
done
