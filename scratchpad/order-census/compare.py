#!/usr/bin/env python3
"""Compares runs of the measure kept by `runs.py` against the base,
definition by definition and order by order.

    python3 -I scratchpad/order-census/compare.py OUT [NAME]...

A definition changed where, in some order, its line differs from the
base's in what today says, what the core says (its fault and its place),
whether the checker admits what the core froze, how its terms compare
with today's, or the digest of what the core froze. The steps are
compared apart: a change in steps with none of the above is work, not a
result.
"""

import collections
import os
import sys

FIELDS = ["file", "begins", "name", "order", "steps", "today", "core", "admitted", "terms",
          "engine's order", "held", "frozen"]
COMPARED = ["today", "core", "admitted", "terms", "frozen"]


def lines_of(path):
    found = {}
    for line in open(path, encoding="utf-8", errors="replace"):
        if line.startswith("#") or not line.strip():
            continue
        values = line.rstrip("\n").split("\t")
        said = {"file": values[0], "begins": values[1], "name": values[2]}
        for field, value in zip(FIELDS[3:], values[3:]):
            said[field] = value.partition(": ")[2]
        found[(said["file"], said["begins"], said["order"])] = said
    return found


def main():
    out = sys.argv[1]
    base = lines_of(os.path.join(out, "base.lines"))
    names = sys.argv[2:] or sorted(name[:-len(".lines")] for name in os.listdir(out)
                                    if name.endswith(".lines") and name != "base.lines")
    definitions = {(file, begins) for file, begins, _ in base}
    print(f"definitions at the base: {len(definitions)}; lines: {len(base)}\n")
    for name in names:
        other = lines_of(os.path.join(out, f"{name}.lines"))
        changed = collections.defaultdict(list)
        steps_only = set()
        missing = set()
        for key, said in base.items():
            there = other.get(key)
            if there is None:
                missing.add(key[:2])
                continue
            fields = [field for field in COMPARED if said[field] != there[field]]
            if fields:
                changed[key[:2]].append((key[2], fields, said, there))
            elif said["steps"] != there["steps"]:
                steps_only.add(key[:2])
        by_field = collections.Counter()
        engine = sum(1 for entries in changed.values() if any(o == "engine" for o, *_ in entries))
        for entries in changed.values():
            for field in {field for _, fields, _, _ in entries for field in fields}:
                by_field[field] += 1
        print(f"## {name}: {len(changed)} definitions changed "
              f"({engine} in the engine's order); steps alone moved in {len(steps_only)}; "
              f"missing {len(missing)}")
        print("by field: " + ", ".join(f"{field} {count}" for field, count in by_field.most_common()))
        for (file, begins), entries in sorted(changed.items()):
            first = sorted(entries, key=lambda entry: entry[0] != "engine")[0]
            order, fields, said, there = first
            print(f"- {file} at {begins} ({said['name'] or '-'}), {len(entries)} orders, "
                  f"first {order}: " + "; ".join(
                      f"{field} {said[field][:90]!r} -> {there[field][:90]!r}" for field in fields))
        print()


if __name__ == "__main__":
    main()
