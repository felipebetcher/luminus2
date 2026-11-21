#!/usr/bin/env python3
"""graph.py PROBE [COMPONENTS]: the calls among the checker's computations,
read from what the probe wrote (probe.rs), by the strongly connected
components of the graph of calls the run made. With COMPONENTS, writes
the table the probe reads (`function component cycle`)."""
import os, sys
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
names = {0: "(rule step)"}
for line in open(os.path.join(HERE, "functions.tsv")):
    n, path, at, name = line.rstrip("\n").split("\t")
    names[int(n)] = f"{path}:{name}"

edges, hist = {}, defaultdict(dict)
for line in open(sys.argv[1]):
    f = line.split()
    if f[0] == "edge":
        edges[(int(f[1]), int(f[2]))] = int(f[3])
    else:
        hist[f[0]][int(f[1])] = int(f[2])

graph = defaultdict(set)
for (a, b) in edges:
    if a:
        graph[a].add(b)
nodes = sorted({x for e in edges for x in e if x})

# Tarjan, iterative.
index, low, on, stack, comp = {}, {}, set(), [], {}
counter = [0]
components = []
for root in nodes:
    if root in index:
        continue
    work = [(root, iter(sorted(graph[root])))]
    index[root] = low[root] = counter[0]; counter[0] += 1; stack.append(root); on.add(root)
    while work:
        v, it = work[-1]
        nxt = next(it, None)
        if nxt is not None:
            if nxt not in index:
                index[nxt] = low[nxt] = counter[0]; counter[0] += 1
                stack.append(nxt); on.add(nxt)
                work.append((nxt, iter(sorted(graph[nxt]))))
            elif nxt in on:
                low[v] = min(low[v], index[nxt])
        else:
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == index[v]:
                members = []
                while True:
                    w = stack.pop(); on.discard(w); members.append(w)
                    if w == v:
                        break
                c = len(components)
                components.append(members)
                for w in members:
                    comp[w] = c

def cycle(c):
    m = components[c]
    return len(m) > 1 or (m[0], m[0]) in edges

total = sum(n for (a, b), n in edges.items() if a)
entries = sum(n for (a, b), n in edges.items() if not a)
inside = sum(n for (a, b), n in edges.items() if a and comp[a] == comp[b] and cycle(comp[a]))
print(f"functions probed that ran: {len(nodes)} of {len(names) - 1}")
print(f"entries from a rule's step: {entries:,}")
print(f"calls among computations:  {total:,}")
print(f"  of them recursive (an edge inside a cycle of the graph): {inside:,} = {100 * inside / total:.1f}%")
print(f"  not recursive: {total - inside:,} = {100 * (total - inside) / total:.1f}%")
print(f"all calls (entries too): {total + entries:,}; recursive {100 * inside / (total + entries):.1f}%")
print()
cyc = sorted((c for c in range(len(components)) if cycle(c)), key=lambda c: -len(components[c]))
for c in cyc:
    m = components[c]
    calls_in = sum(n for (a, b), n in edges.items() if a and comp[a] == c and comp[b] == c)
    print(f"component {c}: {len(m)} functions, {calls_in:,} calls inside")
    if len(m) <= 12:
        print("   ", ", ".join(sorted(names[x] for x in m)))
print()
# Calls into each function, recursive or not, the largest first.
into = defaultdict(lambda: [0, 0])
for (a, b), n in edges.items():
    rec = a and comp[a] == comp[b] and cycle(comp[a])
    into[b][0 if rec else 1] += n
print("calls into a function, recursive / not, the 40 most called:")
for b, (r, nr) in sorted(into.items(), key=lambda kv: -sum(kv[1]))[:40]:
    print(f"  {r + nr:>12,}  rec {r:>12,}  not {nr:>12,}  {names[b]}{'  [cycle]' if cycle(comp[b]) else ''}")
print()
for name in ["depth", "recursive", "deepest", "deepest_recursive"]:
    h = hist.get(name)
    if not h:
        continue
    n = sum(h.values())
    acc, med, p99, p999 = 0, None, None, None
    for d in sorted(h):
        acc += h[d]
        if med is None and acc >= n / 2: med = d
        if p99 is None and acc >= 0.99 * n: p99 = d
        if p999 is None and acc >= 0.999 * n: p999 = d
    mean = sum(d * c for d, c in h.items()) / n
    print(f"{name}: {n:,} counted, mean {mean:.1f}, median {med}, 99% {p99}, 99.9% {p999}, max {max(h)}")
for name in ["bytes_every", "bytes_recursive", "most_bytes_every", "most_bytes_recursive"]:
    h = hist.get(name)
    if not h or max(h) == 0:
        continue
    n = sum(h.values())
    acc, med, p99 = 0, None, None
    for d in sorted(h):
        acc += h[d]
        if med is None and acc >= n / 2: med = d
        if p99 is None and acc >= 0.99 * n: p99 = d
    print(f"{name}: median {med * 64} B, 99% {p99 * 64} B, max {max(h) * 64} B (by 64)")
if len(sys.argv) > 2:
    with open(sys.argv[2], "w") as out:
        for x in sorted(names):
            if x == 0:
                continue
            c = comp.get(x, 100000 + x)
            out.write(f"{x} {c} {1 if x in comp and cycle(c) else 0}\n")

# The calls that must go through the stack where the caller chooses at each
# call: a set of edges whose removal leaves no cycle (a feedback arc set),
# of the fewest calls. Eades, Lin and Smyth's order (1993), weighted, then
# each function moved to its best place while that removes calls.
def feedback(members):
    m = set(members)
    w = {(a, b): n for (a, b), n in edges.items() if a in m and b in m}
    left = set(m)
    s1, s2 = [], []
    def out_w(v): return sum(n for (a, b), n in w.items() if a == v and b in left and b != v)
    def in_w(v): return sum(n for (a, b), n in w.items() if b == v and a in left and a != v)
    while left:
        changed = True
        while changed:
            changed = False
            for v in sorted(left):
                if in_w(v) == 0 and out_w(v) >= 0 and not any(a in left and a != v for (a, b) in w if b == v):
                    s1.append(v); left.discard(v); changed = True
                elif not any(b in left and b != v for (a, b) in w if a == v):
                    s2.insert(0, v); left.discard(v); changed = True
        if left:
            v = max(sorted(left), key=lambda v: out_w(v) - in_w(v))
            s1.append(v); left.discard(v)
    order = s1 + s2
    def cost(order):
        pos = {v: i for i, v in enumerate(order)}
        return sum(n for (a, b), n in w.items() if pos[a] >= pos[b])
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
    return best, sorted(((a, b, n) for (a, b), n in w.items() if pos[a] >= pos[b]), key=lambda e: -e[2])

print()
stacked_total = 0
stacked_edges = []
for c in cyc:
    best, back = feedback(components[c])
    stacked_total += best
    stacked_edges += back
    print(f"component {c}: {best:,} calls must go through the stack, on {len(back)} edges")
    for a, b, n in back[:15]:
        print(f"    {n:>12,}  {names[a]} -> {names[b]}")
print(f"calls that must go through the stack: {stacked_total:,} = {100 * stacked_total / total:.1f}% of the calls among computations")
if len(sys.argv) > 3:
    with open(sys.argv[3], "w") as out:
        for a, b, n in stacked_edges:
            out.write(f"{a} {b}\n")
