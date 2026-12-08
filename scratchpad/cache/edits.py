"""What an edit makes a cache check again, read off a run of the probe.

Usage: python3 -I edits.py PROBE.tsv

A block's identity is its shape over the identities of what it imports
(`probe.patch`): a Merkle hash. An edit of a block changes its
identity, and so the identity of every block that imports it, at any
depth, unless the edit leaves what those read the same: the proof of a
lemma, which no reader unfolds (`language/theory.md`, Lemmas). Each
block's cost is the time its check took in the run of the probe.
"""
import sys
import statistics
from collections import defaultdict

blocks = []          # (identity, path, time, all members proofs)
edges = defaultdict(set)  # identity -> identities that import it
members = defaultdict(list)
order = []
for line in open(sys.argv[1]):
    f = line.rstrip("\n").split("\t")
    if f[0] == "block":
        order.append(len(blocks))
        blocks.append([f[1], f[2].split("|")[0].split("/../../../")[-1], int(f[4]), True, False])
    elif f[0] == "member":
        b = blocks[-1]
        proof = f[3] == "true"
        if f[2] != "-":  # a member with a body
            b[4] = True
            if not proof:
                b[3] = False
    elif f[0] == "edge":
        edges[f[2]].add(f[1])

time_of = defaultdict(int)
for ident, path, t, _, _ in blocks:
    time_of[ident] += t
total = sum(b[2] for b in blocks)


def dependents(ident):
    seen = {ident}
    stack = [ident]
    while stack:
        x = stack.pop()
        for y in edges.get(x, ()):
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


def summary(name, costs):
    costs = sorted(costs)
    if not costs:
        print(f"{name}: none")
        return
    mean = statistics.mean(costs)
    p50 = costs[len(costs) // 2]
    p90 = costs[int(len(costs) * 0.9)]
    print(f"{name}: {len(costs)} edits; again mean {mean/1e6:.2f} s ({mean/total:.1%}), "
          f"median {p50/1e6:.3f} s, p90 {p90/1e6:.2f} s ({p90/total:.0%}), most {costs[-1]/1e6:.1f} s")


print(f"check time of the run: {total/1e6:.1f} s over {len(blocks)} blocks")
lib = [b for b in blocks if b[1].startswith("library/") and b[4]]
lemmas = [b for b in lib if b[3]]
defs = [b for b in lib if not b[3]]
print(f"library blocks with a body: {len(lib)}, of which every body is a proof: {len(lemmas)}")
summary("the proof of a library lemma, cut at its statement", [b[2] for b in lemmas])
summary("the proof of a library lemma, no cut (Merkle over bodies)",
        [sum(time_of[x] for x in dependents(b[0])) for b in lemmas])
summary("the body of a library definition that is no proof",
        [sum(time_of[x] for x in dependents(b[0])) for b in defs])
tests = defaultdict(int)
for ident, path, t, _, _ in blocks:
    if not path.startswith("library/"):
        tests[path] += t
summary("a file of a program (tests, examples), whole", list(tests.values()))
progs = [b for b in blocks if not b[1].startswith("library/")]
summary("one block of a program file", [sum(time_of[x] for x in dependents(b[0])) for b in progs])

# The same edits where the unit is a module: a module is checked again
# whole when it is edited or when what it reaches changed; a lemma's
# proof changes no module's interface, so only its own module is
# checked again.
module_of = {}
module_time = defaultdict(int)
for ident, path, t, _, _ in blocks:
    module_of[ident] = path
    module_time[path] += t
module_edges = defaultdict(set)
for x, ys in edges.items():
    for y in ys:
        if module_of.get(x) != module_of.get(y):
            module_edges[module_of.get(x)].add(module_of.get(y))


def module_dependents(m):
    seen = {m}
    stack = [m]
    while stack:
        x = stack.pop()
        for y in module_edges.get(x, ()):
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


summary("modules: the proof of a library lemma, cut at its statement",
        [module_time[b[1]] for b in lemmas])
summary("modules: the body of a library definition that is no proof",
        [sum(module_time[m] for m in module_dependents(b[1])) for b in defs])
summary("modules: the proof of a library lemma, no cut",
        [sum(module_time[m] for m in module_dependents(b[1])) for b in lemmas])
