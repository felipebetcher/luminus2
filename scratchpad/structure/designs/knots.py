"""For each crate: the largest item cycle (the knot), and how the rest of
the crate's items stand to it: below (the knot reaches it), above (it
reaches the knot), beside (neither). Whole workspace graph, source view."""
import sqlite3, collections, sys
sys.setrecursionlimit(1000000)
db = sqlite3.connect('/Users/me/dev/luminus2/compiler/target/structure/facts.sqlite')
items = {}
for key, package, kind, parent, module, path, test_only in db.execute(
        "select key, package, kind, parent, module, path, test_only from items"):
    items[key] = (package, kind, parent, module, path, test_only)
# an owner: the item itself; fields/variants fold into their parent type
def owner(key):
    seen = 0
    while key in items and items[key][1] in ('field', 'variant') and items[key][2] in items and seen < 5:
        key = items[key][2]; seen += 1
    return key
edges = collections.defaultdict(set)
for table in ('names', 'uses'):
    for o, t in db.execute(f"select owner, target from {table} where view='source'"):
        if o in items and t in items:
            a, b = owner(o), owner(t)
            if a != b and not items[a][5] and not items[b][5]:
                edges[a].add(b)
nodes = set(edges) | {b for bs in edges.values() for b in bs}
# Tarjan, iterative
index = {}; low = {}; onstack = set(); stack = []; comps = []; counter = [0]
for root in nodes:
    if root in index: continue
    work = [(root, iter(edges.get(root, ())))]
    index[root] = low[root] = counter[0]; counter[0] += 1; stack.append(root); onstack.add(root)
    while work:
        node, it = work[-1]
        advanced = False
        for nxt in it:
            if nxt not in index:
                index[nxt] = low[nxt] = counter[0]; counter[0] += 1; stack.append(nxt); onstack.add(nxt)
                work.append((nxt, iter(edges.get(nxt, ())))); advanced = True; break
            elif nxt in onstack:
                low[node] = min(low[node], index[nxt])
        if advanced: continue
        work.pop()
        if work: low[work[-1][0]] = min(low[work[-1][0]], low[node])
        if low[node] == index[node]:
            comp = []
            while True:
                w = stack.pop(); onstack.discard(w); comp.append(w)
                if w == node: break
            comps.append(comp)
big = [c for c in comps if len(c) >= 10]
big.sort(key=len, reverse=True)
print("components of 10+ items (whole workspace, types folded with fields):")
for c in big:
    by = collections.Counter(items[k][0] for k in c)
    print(len(c), dict(by))
knot = set()
for c in big: knot |= set(c)
def reach(start, graph):
    seen = set(start); todo = list(start)
    while todo:
        n = todo.pop()
        for m in graph.get(n, ()):
            if m not in seen: seen.add(m); todo.append(m)
    return seen
back = collections.defaultdict(set)
for a, bs in edges.items():
    for b in bs: back[b].add(a)
print()
print("per crate: items / knot / above knot / below knot / beside (crate's own knot)")
packages = sorted({items[k][0] for k in nodes})
result = {}
for p in packages:
    own = [k for k in nodes if items[k][0] == p and items[k][1] not in ('module', 'impl', 'use')]
    pk = {k for k in own if k in knot}
    if not pk:
        print(f"{p}: {len(own)} items, no knot"); continue
    down = reach(pk, edges) - pk
    up = reach(pk, back) - pk
    below = [k for k in own if k in down and k not in pk]
    above = [k for k in own if k in up and k not in pk]
    beside = [k for k in own if k not in down and k not in up and k not in pk]
    print(f"{p}: {len(own)} items / knot {len(pk)} / above {len(above)} / below {len(below)} / beside {len(beside)}")
    result[p] = (pk, set(above), set(below), set(beside))
import pickle
pickle.dump((items, {a: list(b) for a, b in edges.items()}, result), open('/tmp/luminus-design/knots.pickle', 'wb'))
