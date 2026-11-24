#!/usr/bin/env python3
"""Each definition a run measured beside its line in a base run, both kept
by `measure.py --keep`: steps in each order, and what the core said, the
checker admitted and the terms, where they differ.

    python3 -I scratchpad/engine-prototype/against.py BASE TIP
"""

import sys


def lines(path):
    found = {}
    with open(path) as kept:
        for line in kept:
            if line.startswith("#"):
                continue
            fields = line.rstrip("\n").split("\t")
            said = dict(field.split(": ", 1) for field in fields[3:] if ": " in field)
            name = fields[0].split("/tests/")[-1].split("/library/")[-1]
            found[(name, fields[2], said["order"])] = said
    return found


def main():
    base, tip = lines(sys.argv[1]), lines(sys.argv[2])
    for key in sorted(tip):
        now, was = tip[key], base.get(key)
        if was is None:
            print(f"{key}: not in the base")
            continue
        moved = [field for field in ("core", "admitted", "terms", "engine's order")
                 if now.get(field) != was.get(field)]
        said = "; ".join(f"{field}: {was.get(field)} -> {now.get(field)}" for field in moved)
        print(f"{key[0]} {key[1]} [{key[2]}] steps {was['steps']} -> {now['steps']}"
              + (f"  MOVED {said}" if said else ""))


if __name__ == "__main__":
    main()
