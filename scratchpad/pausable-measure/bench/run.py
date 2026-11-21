#!/usr/bin/env python3
"""run.py TARGET_DIR: each shape in each profile, five times; the median
instructions and cycles per call and the fastest time per call, and the
cost of each kind of call solved from the shapes (README.md beside)."""
import statistics, subprocess, sys

target = sys.argv[1]
shapes = ["plain", "every", "every_direct", "recursive", "recursive_direct"]
profiles = [("release", "release"), ("test (opt-level 1)", "debug"), ("unoptimized", "unoptimized")]
for stops in ([], ["stops"]):
    for label, folder in profiles:
        rows = {}
        for shape in shapes:
            runs = []
            for _ in range(5):
                out = subprocess.run([f"{target}/{folder}/pausable_bench", shape] + stops,
                                     capture_output=True, text=True, check=True).stdout
                runs.append(dict(f.split("=") for f in out.strip().split("\t")))
            r = runs[0]
            rows[shape] = {
                "i": statistics.median(float(x["instructions_per_call"]) for x in runs),
                "c": statistics.median(float(x["cycles_per_call"]) for x in runs),
                "ns": min(float(x["nanoseconds_per_call"]) for x in runs),
                "E": int(r["evaluate"]), "A": int(r["apply"]), "R": int(r["read"]),
                "frames": (r["frame_bytes_evaluate"], r["frame_bytes_apply"]),
                "asked": r["asked"],
            }
        print(f"\n{label}{', ' + stops[0] if stops else ''}: per call (evaluate, apply and read calls)")
        print(f"  {'shape':18} {'instr':>8} {'cycles':>8} {'ns':>7}  frames (evaluate, apply bytes), asked")
        for shape in shapes:
            r = rows[shape]
            print(f"  {shape:18} {r['i']:8.1f} {r['c']:8.1f} {r['ns']:7.2f}  {r['frames']}, {r['asked']}")
        r = rows["plain"]
        E, A, R = r["E"], r["A"], r["R"]
        calls = E + A + R
        # every: all E + A + R calls pushed (the root's push counted too).
        # recursive: E pushed (evaluate is always reached by a call that
        # closes a cycle), A + R nested.
        for kind, every, rec in (("driver", "every", "recursive"), ("direct", "every_direct", "recursive_direct")):
            for unit, key in (("instructions", "i"), ("ns", "ns")):
                stacked = (rows[every][key] - r[key]) * calls / calls
                nested = ((rows[rec][key] - r[key]) * calls - stacked * E) / (A + R)
                print(f"  {kind}: a stacked call costs {stacked:+.1f} {unit} over a plain call, a nested call {nested:+.1f}")
        print(f"  calls per run: evaluate {E}, apply {A}, read {R}")
