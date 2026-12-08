"""Counts the questions of a run of the probe that repeat by shape.

Usage: python3 -I repeats.py PROBE.tsv

Each line of the probe is a block, a member or a decided goal of a
block a check froze, with its shape hashed with no name
(`probe.patch`). A program is the file whose check froze it: a file of
the library checked once in the base counts once.
"""
import sys
from collections import Counter, defaultdict

blocks, members, decided = [], [], []
for line in open(sys.argv[1]):
    f = line.rstrip("\n").split("\t")
    if f[0] == "block":
        blocks.append((f[1], f[2], f[3]))
    elif f[0] == "member":
        members.append((f[1], f[2], f[3] == "true", f[4], int(f[5]), f[6], f[7]))
    elif f[0] == "decided":
        decided.append((f[1], f[2], int(f[3]), f[4], f[5]))


def where(program):
    path = program.split("|")[0]
    for top in ("/library/", "/tests/", "/examples/"):
        if top in path:
            return top.strip("/")
    return "other"


def report(name, keys):
    """keys: list of (key, program)."""
    total = len(keys)
    shapes = Counter(k for k, _ in keys)
    programs = defaultdict(set)
    for k, p in keys:
        programs[k].add(p)
    repeated = sum(c for k, c in shapes.items() if c > 1)
    across = sum(shapes[k] for k in shapes if len(programs[k]) > 1)
    saved = total - len(shapes)
    print(f"{name}: {total} in all, {len(shapes)} shapes; "
          f"{repeated} ({repeated / max(total, 1):.0%}) have a shape met more than once, "
          f"{across} ({across / max(total, 1):.0%}) one met in another file too; "
          f"a cache by shape would answer {saved} ({saved / max(total, 1):.0%})")


print(f"files: {len({p for _, p, _ in blocks})}")
report("blocks", [(h, p) for h, p, _ in blocks])
report("blocks that stood", [(h, p) for h, p, s in blocks if s == "true"])
for top in ("library", "tests", "examples"):
    report(f"  blocks of {top}", [(h, p) for h, p, _ in blocks if where(p) == top])
report("members, type and body", [((t, b), p) for t, b, _, _, _, p, _ in members])
report("members, type", [(t, p) for t, b, _, _, _, p, _ in members])
lemmas = [m for m in members if m[2]]
report("lemmas (give a proof), type", [(t, p) for t, b, _, _, _, p, _ in lemmas])
report("lemmas, type and body", [((t, b), p) for t, b, _, _, _, p, _ in lemmas])
defs = [m for m in members if not m[2] and m[1] != "-"]
report("definitions that are no proof, type and body", [((t, b), p) for t, b, _, _, _, p, _ in defs])
report("decided goals", [(g, p) for g, _, _, p, _ in decided])
report("decided terms whole (goal and certificate)", [(w, p) for _, w, _, p, _ in decided])
words = sum(w for _, _, w, _, _ in decided)
print(f"decided: certificate words {words}")
# Repeats of decided goals, by where.
for top in ("library", "tests", "examples"):
    report(f"  decided goals of {top}", [(g, p) for g, _, _, p, _ in decided if where(p) == top])
# The goals most repeated.
shapes = Counter(g for g, _, _, _, _ in decided)
print("most repeated decided goals:", shapes.most_common(10))
