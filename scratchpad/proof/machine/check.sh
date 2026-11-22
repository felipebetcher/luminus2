#!/bin/sh
# Runs the catalogue's cases on Machine.v beside Design.v. Builds the
# design's files as of the commit the catalogue names, and the catalogue
# as it is, in build/, once: again only where the pin or the catalogue
# changed. Builds Machine.v every time, writes Cases.v from the
# catalogue's theorems (generate.py) and prints how each case ends on
# both.
set -e
cd "$(dirname "$0")"
design=71d2a69d
model="Design DCore DSimulate DCoverage DExact DCutoff DNeeded DReuse DBounds Wakes DPuts Records"
catalogue="Library Context Remembering Improving TakingBack Refinement Waking Choosing Walks Evidence Limits Reporting Computing Orders"
coqc() { opam exec --switch=luminus-model -- coqc "$@"; }
stamp="$design $(cd ../catalogue && cat $(for f in $catalogue; do echo $f.v; done) | shasum | cut -d' ' -f1)"
if [ "$(cat build/stamp 2>/dev/null)" != "$stamp" ]; then
  rm -rf build && mkdir -p build/proof build/catalogue build/machine
  for file in $model; do git show "$design:scratchpad/proof/$file.v" > "build/proof/$file.v"; done
  (cd build/proof && for file in $model; do coqc -Q . Proof "$file.v"; done)
  for file in $catalogue; do cp "../catalogue/$file.v" build/catalogue/; done
  (cd build/catalogue && for file in $catalogue; do coqc -Q ../proof Proof -Q . Catalogue "$file.v"; done)
  echo "$stamp" > build/stamp
fi
# The machine's fuel is enough for every unification but too large to
# compute; the cases run with a constant, where cutting short only blocks.
sed -e 's/ : nat := enough_steps s eqs\./ : nat := 4096./' -e 's/ : nat := enough_walk s x\./ : nat := 4096./' ../Machine.v > build/proof/Machine.v
[ "$(grep -c ' : nat := 4096\.' build/proof/Machine.v)" = 2 ]
(cd build/proof && coqc -Q . Proof Machine.v 2>&1 | grep -v "^Warning\|register-all\|Scheme All\|nested using" || true)
cp Library.v build/machine/
python3 generate.py ../catalogue > build/machine/Cases.v
(cd build/machine && coqc -Q ../proof Proof -Q ../catalogue Catalogue -Q . OnMachine Library.v &&
 coqc -Q ../proof Proof -Q ../catalogue Catalogue -Q . OnMachine Cases.v)
