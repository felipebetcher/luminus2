#!/usr/bin/env python3
"""Runs the whole measure once for each configuration of the order
census, one after another, each kept in OUT/NAME.lines, the census of
reads of the base in OUT/census-base/.

    python3 -I scratchpad/order-census/runs.py OUT [NAME]...

A configuration is a set of the knobs of `luminus_structures::census`
and `LUMINUS_NUMBERING`; a run already kept is not run again.
"""

import os
import subprocess
import sys

ROUND = os.path.dirname(os.path.abspath(__file__))
REPOSITORY = os.path.dirname(os.path.dirname(ROUND))
MEASURE = os.path.join(REPOSITORY, "scratchpad", "kernel-on-machine", "measure.py")


def every(seed):
    return {"LUMINUS_ORDER": seed, "LUMINUS_HASH": seed, "LUMINUS_MAP_ORDER": seed,
            "LUMINUS_NUMBERING": seed}


CONFIGURATIONS = {
    "base": {},
    "again": {},
    "order-11": {"LUMINUS_ORDER": "11"},
    "hash-11": {"LUMINUS_HASH": "11"},
    "map-11": {"LUMINUS_MAP_ORDER": "11"},
    "numbering-11": {"LUMINUS_NUMBERING": "11"},
    "every-22": every("22"),
    "every-33": every("33"),
    # The census of reads again, with its places named through the
    # helpers that read as it stands, and with every knob on, to count
    # what each knob reached.
    "census-plain": {},
    "census-every-22": every("22"),
}


def main():
    out = os.path.abspath(sys.argv[1])
    names = sys.argv[2:] or list(CONFIGURATIONS)
    os.makedirs(out, exist_ok=True)
    for name in names:
        kept = os.path.join(out, f"{name}.lines")
        if os.path.exists(kept):
            continue
        environment = dict(os.environ, CARGO_BUILD_JOBS="4", **CONFIGURATIONS[name])
        for knob in ("LUMINUS_ORDER", "LUMINUS_HASH", "LUMINUS_MAP_ORDER", "LUMINUS_NUMBERING",
                     "LUMINUS_CENSUS"):
            if knob not in CONFIGURATIONS[name]:
                environment.pop(knob, None)
        if name == "base" or name.startswith("census-"):
            census = os.path.join(out, "census-" + name.removeprefix("census-"))
            os.makedirs(census, exist_ok=True)
            environment["LUMINUS_CENSUS"] = census
        print(f"== {name}", flush=True)
        with open(os.path.join(out, f"{name}.table"), "w") as table:
            subprocess.run([sys.executable, "-I", MEASURE, "--keep", kept + ".part"],
                           env=environment, stdout=table, stderr=subprocess.STDOUT,
                           cwd=REPOSITORY)
        os.replace(kept + ".part", kept)


if __name__ == "__main__":
    main()
