#!/usr/bin/env python3
"""summary.py DIRECTORY: the checker's instructions in each form and
profile, from the measure files `NAME-PROFILE-RUN.measure` net.sh wrote,
the mean of the runs that checked every block, less what the counts of
runs after a stop cost (a pair of thread_counts calls: 3502 instructions,
1749 of them inside the span they count)."""
import collections, glob, os, re, sys

PAIR, INSIDE = 3502, 1749
runs = collections.defaultdict(list)
for path in glob.glob(os.path.join(sys.argv[1], "*.measure")):
    m = re.fullmatch(r"(.+)-(test|release)-(\w)\.measure", os.path.basename(path))
    if not m:
        continue
    total, blocks = collections.Counter(), 0
    for line in open(path):
        f = line.rstrip("\n").split("\t")
        if f[0] != "measure":
            continue
        blocks += 1
        for field in f[1:]:
            k, v = field.split("=", 1)
            if k == "stops_at":
                for site, count in enumerate(v.strip("[]").split(", ")):
                    total[f"stops_at_{site}"] += int(count)
            elif k not in ("crossings_so_far", "copies"):
                total[k] += int(v)
    if blocks >= 29011:
        runs[(m.group(1), m.group(2))].append(total)

def mean(name, profile, key):
    values = [r[key] for r in runs[(name, profile)]]
    return sum(values) / len(values) if values else None

rows = {}
for (name, profile), totals in runs.items():
    measured = mean(name, profile, "again_runs")
    instructions = mean(name, profile, "instructions") - measured * PAIR
    again = mean(name, profile, "again_instructions") - measured * INSIDE
    cycles = mean(name, profile, "cycles")
    rows[(name, profile)] = (instructions / 1e9, again / 1e9, cycles / 1e9, len(totals))

order = ["Base", "Base+R1", "P", "P+R1", "R2", "R3", "R1+R2", "All", "Copy", "Copy2", "Outlined", "Wait",
         "Plain", "Current", "NoWait", "Convert", "ConvertTrials"]
for profile in ("test", "release"):
    base = rows.get(("Base", profile))
    base1 = rows.get(("Base+R1", profile))
    p = rows.get(("P", profile))
    plain = rows.get(("Plain", profile))
    current = rows.get(("Current", profile))
    print(f"\n{profile}: checker instructions (G), corrected; runs that checked every block")
    print(f"  {'form':10} {'instr':>8} {'vs P':>8} {'vs Base':>8} {'vs Base+R1':>10} {'vs Plain':>8} {'vs Current':>10} {'after stops':>11} {'cycles':>7} runs")
    for name in order:
        r = rows.get((name, profile))
        if not r:
            continue
        i, a, c, n = r
        vs = lambda ref: f"{100 * (i - ref[0]) / ref[0]:+7.1f}%" if ref else "     -"
        print(f"  {name:10} {i:8.2f} {vs(p):>8} {vs(base):>8} {vs(base1):>10} {vs(plain):>8} {vs(current):>10} {a:11.2f} {c:7.1f} {n}")
