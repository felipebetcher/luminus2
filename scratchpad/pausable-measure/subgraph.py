#!/usr/bin/env python3
"""subgraph.py PROBE FILE NAME...: the fewest calls that break every cycle
among the named functions of FILE (the converted ones), by the counts the
probe wrote; prints `caller callee calls` for each edge that must push."""
import os, sys
sys.argv, args = sys.argv[:2], sys.argv[1:]
probe, file, wanted = args[0], args[1], set(args[2:])
HERE = os.path.dirname(os.path.abspath(__file__))
names = {}
for line in open(os.path.join(HERE, "functions.tsv")):
    n, path, at, name = line.rstrip("\n").split("\t")
    if path == file and name in wanted:
        names[int(n)] = name
edges = {}
for line in open(probe):
    f = line.split()
    if f[0] == "edge" and int(f[1]) in names and int(f[2]) in names:
        edges[(int(f[1]), int(f[2]))] = int(f[3])
nodes = sorted(names)
def cost(order):
    pos = {v: i for i, v in enumerate(order)}
    return sum(n for (a, b), n in edges.items() if pos[a] >= pos[b])
# Start from the order of fewest backward calls found by moving each
# function to its best place, from a sort by calls out minus calls in.
order = sorted(nodes, key=lambda v: -(sum(n for (a, b), n in edges.items() if a == v) - sum(n for (a, b), n in edges.items() if b == v)))
best = cost(order)
improved = True
while improved:
    improved = False
    for v in list(order):
        base = [x for x in order if x != v]
        for i in range(len(base) + 1):
            cand = base[:i] + [v] + base[i:]
            c = cost(cand)
            if c < best:
                best, order, improved = c, cand, True
pos = {v: i for i, v in enumerate(order)}
total = sum(edges.values())
print(f"# calls among them {total:,}; must push {best:,} ({100 * best / total:.1f}%)")
for (a, b), n in sorted(edges.items(), key=lambda e: -e[1]):
    if pos[a] >= pos[b]:
        print(names[a], names[b], n)
