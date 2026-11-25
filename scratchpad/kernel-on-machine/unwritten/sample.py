#!/usr/bin/env python3
"""The sample of `unwritten.md`: draws it, runs it, and counts it.

    python3 -I sample.py draw
    python3 -I compiler/capped.py --seconds 300 python3 -I sample.py run BINARY [--jobs N]
    python3 -I sample.py tally

BINARY is the test binary of `programs` (`luminus_cli`), built in the
profile `cargo test` builds. Run from the root of the worktree.

`draw` writes `programs.tsv` and `library.tsv` beside this script:

- every folder of `tests/` but `syntax/` is a stratum, and its programs,
  named as the net names them (a folder holding `main.lus` is one), are
  sorted by path; one in `STEP_TESTS` is taken, from a start drawn from
  `SEED`, and at least two of each folder. A program is measured whole.
- every file of `library/` is a stratum, and its definitions, read as a
  line at column zero `[public] [external] NAME =` or `NAME:`, one for
  each name, in the order of the file; one in `STEP_LIBRARY` is taken, from
  a start drawn from `SEED`, and at least one of each file. A definition of
  the library is measured alone, `definition=NAME library`.

`run` measures what the two lists name, one process to an entry under
`compiler/capped.py --cap 3 --seconds 60`, `LUMINUS_THREADS=1`, and appends one
JSON line to `results.jsonl` for each: the measure's lines and how the
process ended. An entry already in `results.jsonl` is not run again, so a
run stopped by its limit is taken up by the next.

`tally` reads `results.jsonl` and prints the counts of `unwritten.md`.
A filter of the net is a part of a path, so a program's run also
measures programs whose path it begins: only the rows of its own files
are kept. A module of the library outside the base gives no line under
`library` (`luminus_cli/tests/measure/mod.rs`), so its entries count
nothing, and no test reaches those modules but `trade.lus`.
"""

import collections
import json
import math
import os
import random
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.getcwd()
SEED = 20261125
STEP_TESTS = 3
STEP_LIBRARY = 5
DEFINITION = re.compile(r"^(?:public +)?(?:external +)?([A-Za-z_][A-Za-z0-9_]*) *[=:]")


def programs_under(directory, under=""):
    """The programs as the net names them (`runner::programs`)."""
    found = []
    for entry in sorted(os.listdir(directory)):
        path = os.path.join(directory, entry)
        name = under + entry
        if os.path.isdir(path):
            if os.path.isfile(os.path.join(path, "main.lus")):
                found.append(name)
            else:
                found.extend(programs_under(path, name + "/"))
        elif name.endswith(".lus"):
            found.append(name)
    return found


def systematic(items, step, chosen, least):
    """One in `step` of `items`, from a start `chosen` draws, at least `least`."""
    if len(items) <= least:
        return list(items)
    start = chosen.randrange(step)
    taken = items[start::step]
    if len(taken) < least:
        rest = [item for item in items if item not in taken]
        added = chosen.sample(rest, least - len(taken))
        taken = [item for item in items if item in taken or item in added]
    return taken


def draw():
    chosen = random.Random(SEED)
    tests = os.path.join(ROOT, "tests")
    with open(os.path.join(HERE, "programs.tsv"), "w") as out:
        for folder in sorted(os.listdir(tests)):
            path = os.path.join(tests, folder)
            if folder == "syntax" or not os.path.isdir(path):
                continue
            programs = programs_under(path, folder + "/")
            for program in systematic(programs, STEP_TESTS, chosen, 2):
                out.write(f"{folder}\t{len(programs)}\t{program}\n")
    library = os.path.join(ROOT, "library")
    with open(os.path.join(HERE, "library.tsv"), "w") as out:
        for file in sorted(os.listdir(library)):
            if not file.endswith(".lus"):
                continue
            names = []
            for line in open(os.path.join(library, file)):
                found = DEFINITION.match(line)
                if found and found.group(1) not in names:
                    names.append(found.group(1))
            for name in systematic(names, STEP_LIBRARY, chosen, 1):
                out.write(f"{file}\t{len(names)}\t{name}\n")


def entries():
    """Every entry of the two lists: (key, stratum, its size, arguments)."""
    listed = []
    for line in open(os.path.join(HERE, "programs.tsv")):
        folder, size, program = line.rstrip("\n").split("\t")
        listed.append((program, "tests/" + folder, int(size),
                       [program[:-4] if program.endswith(".lus") else program]))
    for line in open(os.path.join(HERE, "library.tsv")):
        file, size, name = line.rstrip("\n").split("\t")
        listed.append((f"library/{file}:{name}", "library/" + file, int(size),
                       [f"definition={name}", "library"]))
    return listed


def relative(path):
    path = os.path.normpath(path)
    for root in ("tests", "library"):
        marker = os.sep + root + os.sep
        if marker in path:
            return root + "/" + path.split(marker, 1)[1]
    return path


def one(binary, entry):
    key, stratum, size, arguments = entry
    with tempfile.NamedTemporaryFile(suffix=".tsv", delete=False) as out:
        lines_file = out.name
    command = ["python3", "-I", os.path.join(ROOT, "compiler", "capped.py"), "--cap", "3", "--seconds", "60",
               binary, "net=measure", f"measure={lines_file}"] + arguments
    environment = dict(os.environ, LUMINUS_THREADS="1")
    process = subprocess.run(command, cwd=os.path.join(ROOT, "compiler"), env=environment,
                             capture_output=True, text=True)
    ended = {0: "ended", 124: "timeout", 137: "capped"}.get(process.returncode,
                                                            f"exit {process.returncode}")
    rows = []
    for line in open(lines_file).read().splitlines():
        if line.startswith("#"):
            continue
        fields = line.split("\t")
        row = {"file": relative(fields[0]), "begins": int(fields[1]), "name": fields[2]}
        for field in fields[3:]:
            name, _, value = field.partition(": ")
            row[name] = value
        if key.startswith("library/"):
            file, name = key.split(":")
            if row["file"] != file or row["name"] != name:
                continue
        rows.append(row)
    os.unlink(lines_file)
    panics = [line for line in process.stderr.splitlines() if "panicked" in line][:3]
    return {"key": key, "stratum": stratum, "size": size, "ended": ended, "rows": rows,
            "panics": panics}


def run(binary, jobs):
    results = os.path.join(HERE, "results.jsonl")
    done = set()
    if os.path.exists(results):
        done = {json.loads(line)["key"] for line in open(results)}
    left = [entry for entry in entries() if entry[0] not in done]
    print(f"{len(done)} done, {len(left)} left", file=sys.stderr)
    with ThreadPoolExecutor(jobs) as pool, open(results, "a") as written:
        for result in pool.map(lambda entry: one(binary, entry), left):
            written.write(json.dumps(result) + "\n")
            written.flush()


def kept(result):
    """The rows of an entry that are of what was drawn: a filter of the net
    is a part of a path, so `equality/casts` also runs `casts_dependent`."""
    key = result["key"]
    if key.startswith("library/"):
        return result["rows"]
    path = "tests/" + key
    return [row for row in result["rows"]
            if row["file"] == path or row["file"].startswith(path + "/")]


def family(row):
    """The family of a definition's row: `stands`, `apart FORM`, or the
    wrong or the reason the core gives."""
    core = re.sub(r" at \d+\.\.\d+$", "", row["core"])
    if core.startswith("stopped Some(FedBack"):
        return "stopped: FedBack"
    if core.startswith("stopped"):
        return "stopped: other"
    return core


def estimate_of(strata, part, count_of):
    """The estimate of the whole of `count_of` over the strata whose name
    begins with `part`, and its standard error: a stratified sample of
    clusters (a program, or one definition of the library), each stratum
    drawn without replacement."""
    total, variance = 0.0, 0.0
    for name, stratum in strata.items():
        if not name.startswith(part):
            continue
        counts = [count_of(rows) for rows in stratum["units"]]
        n, size = len(counts), stratum["size"]
        mean = sum(counts) / n
        total += size * mean
        if n > 1:
            spread = sum((c - mean) ** 2 for c in counts) / (n - 1)
            variance += size * size * (1 - n / size) * spread / n
    return total, math.sqrt(variance)


def tally(results):
    loaded = [json.loads(line) for line in open(results)]
    strata = {}
    for result in loaded:
        strata.setdefault(result["stratum"], {"size": result["size"], "units": []})
        rows = kept(result)
        if result["ended"] != "ended" and not rows:
            rows = [{"file": result["key"], "begins": 0, "name": "*", "today": "?",
                     "core": "process " + result["ended"]}]
        strata[result["stratum"]]["units"].append(rows)
    # A member refused beside another is counted with what the other got.
    for stratum in strata.values():
        for rows in stratum["units"]:
            blocks = {}
            for row in rows:
                blocks.setdefault((row["file"], row.get("steps"), row.get("held")), []).append(row)
            for row in rows:
                row["family"] = family(row)
                if row["family"] == "unadmitted, refused beside it":
                    erred = [family(other) for other in
                             blocks[(row["file"], row.get("steps"), row.get("held"))]
                             if not family(other).startswith(("stands", "unadmitted"))]
                    row["beside"] = erred[0] if erred else "?"
    # The estimate of the whole for each (family, today stands).
    def estimate(count_of):
        return estimate_of(strata, "", count_of)
    sampled, units = collections.Counter(), collections.defaultdict(set)
    for name, stratum in strata.items():
        for index, rows in enumerate(stratum["units"]):
            for row in rows:
                stands = row["today"] == "stands"
                sampled[(row["family"], stands)] += 1
                units[(row["family"], stands)].add((name, index))
                if "beside" in row:
                    sampled[("beside: " + row["beside"], stands)] += 1
                    units[("beside: " + row["beside"], stands)].add((name, index))
    for part in ("tests/", "library/"):
        whole, error = estimate_of(strata, part, len)
        count = sum(len(rows) for name, stratum in strata.items() if name.startswith(part)
                    for rows in stratum["units"])
        print(f"{part:9s} definitions sampled {count}, the whole {whole:.0f} ± {error:.0f}")
    wrong = lambda rows: sum(1 for row in rows if row["today"] == "stands"
                             and row["family"] != "stands")
    print("today stands and the core does not: %d, the whole %.0f ± %.0f" % (
        sum(wrong(rows) for stratum in strata.values() for rows in stratum["units"]),
        *estimate(wrong)))
    print("sampled  whole ± error  programs  today  family")
    for (name, stands), count in sorted(sampled.items(), key=lambda kv: (-kv[1], kv[0])):
        def count_of(rows, name=name, stands=stands):
            return sum(1 for row in rows if (row["today"] == "stands") == stands and
                       (row["family"] == name or "beside: " + row.get("beside", "") == name))
        whole, error = estimate(count_of)
        today = "today stands" if stands else "today refuses"
        print(f"{count:5d}  {whole:7.0f} ± {error:5.0f}  {len(units[(name, stands)]):3d}  "
              f"{today:13s}  {name}")


if __name__ == "__main__":
    arguments = sys.argv[1:]
    if arguments == ["draw"]:
        draw()
    elif arguments[:1] == ["run"] and len(arguments) >= 2:
        jobs = int(arguments[3]) if arguments[2:3] == ["--jobs"] else 2
        run(os.path.abspath(arguments[1]), jobs)
    elif arguments == ["tally"]:
        tally(os.path.join(HERE, "results.jsonl"))
    else:
        sys.exit(__doc__)
