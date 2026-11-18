#!/bin/sh
# Runs the catalogue's cases on Machine.v beside Design.v. Builds the
# design's files as of the commit the catalogue names, Machine.v and the
# catalogue as they are, in build/, writes Cases.v from the catalogue's
# theorems (generate.py) and prints how each case ends on both.
set -e
cd "$(dirname "$0")"
design=71d2a69d
model="Design DCore DSimulate DCoverage DExact DCutoff DNeeded DReuse DBounds Wakes DPuts Records"
catalogue="Library Context Remembering Improving TakingBack Refinement Waking Choosing Walks Evidence Limits Reporting Computing Orders"
coqc() { opam exec --switch=luminus-model -- coqc "$@"; }
rm -rf build && mkdir -p build/proof build/catalogue build/machine
for file in $model; do git show "$design:scratchpad/proof/$file.v" > "build/proof/$file.v"; done
cp ../Machine.v build/proof/
(cd build/proof && for file in $model Machine; do coqc -Q . Proof "$file.v" 2>&1 | grep -v "^Warning\|register-all\|Scheme All\|nested using" || true; done)
for file in $catalogue; do cp "../catalogue/$file.v" build/catalogue/; done
(cd build/catalogue && for file in $catalogue; do coqc -Q ../proof Proof -Q . Catalogue "$file.v"; done)
cp Library.v build/machine/
python3 generate.py ../catalogue > build/machine/Cases.v
(cd build/machine && coqc -Q ../proof Proof -Q ../catalogue Catalogue -Q . OnMachine Library.v &&
 coqc -Q ../proof Proof -Q ../catalogue Catalogue -Q . OnMachine Cases.v)
