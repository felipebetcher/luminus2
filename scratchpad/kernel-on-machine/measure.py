#!/usr/bin/env python3
"""The measure of the elaborator's core (design.md, The measure).

    python3 -I scratchpad/kernel-on-machine/measure.py [--cap GB] [--jobs N]
        [--seconds S] [--keep FILE] [FILTER]...

Runs the programs net with LUMINUS_ELABORATION set, one folder of tests/
to a process, each process under a cap on its memory and its time. A
folder whose process passes either is run again one program to a process,
and a program that passes it alone is reported stopped: its definitions
are left out of the table. A filter is a folder of tests/ or a program,
as the net names it; with none, every folder but syntax/.

Each definition is counted once, by its first line (a file is checked
again under each tuning). The table:

- the same: both stand, the checker admits the frozen block, the terms
  are the same;
- counted apart: the core met a form no rule reads (any verdict today);
- refused by the core where today stands, with a fault / with no fault
  (the core's run ended with no fault to name);
- both stand, the terms part; frozen blocks the checker does not admit;
- today refuses: the core at the same place, elsewhere, stands, or ends
  with no fault.
"""

import argparse
import collections
import os
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

ROUND = os.path.dirname(os.path.abspath(__file__))
REPOSITORY = os.path.dirname(os.path.dirname(ROUND))
COMPILER = os.path.join(REPOSITORY, "compiler")
TESTS = os.path.join(REPOSITORY, "tests")


def test_binary():
    """Builds the programs net and gives its path."""
    environment = dict(os.environ, CARGO_BUILD_JOBS=os.environ.get("CARGO_BUILD_JOBS", "4"))
    built = subprocess.run(
        ["cargo", "test", "-p", "luminus_cli", "--test", "programs", "--no-run"],
        cwd=COMPILER, env=environment, capture_output=True, text=True,
    )
    found = re.search(r"Executable tests/programs.rs \((.*)\)", built.stderr)
    if built.returncode != 0 or not found:
        sys.exit(built.stderr)
    return os.path.join(COMPILER, found.group(1))


def programs_under(directory, under=""):
    """The programs as the net names them (`runner::collect`)."""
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


def resident_bytes(pid):
    shown = subprocess.run(["ps", "-o", "rss=", "-p", str(pid)], capture_output=True, text=True)
    return int(shown.stdout.strip() or 0) * 1024


def run(binary, filter_, cap, seconds):
    """Runs the net on one filter: its lines, the highest memory, and why
    it was stopped, None where it ended."""
    with tempfile.NamedTemporaryFile(prefix="measure-", suffix=".txt", delete=False) as out:
        lines_path = out.name
    environment = dict(os.environ, LUMINUS_ELABORATION=lines_path, LUMINUS_THREADS="2")
    process = subprocess.Popen(
        [binary, "net=programs", filter_], cwd=COMPILER, env=environment,
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    started, highest, stopped = time.monotonic(), 0, None
    while process.poll() is None:
        highest = max(highest, resident_bytes(process.pid))
        if highest > cap:
            stopped = f"past {cap >> 30} GB"
        elif time.monotonic() - started > seconds:
            stopped = f"past {seconds} s"
        if stopped:
            process.kill()
            process.wait()
            break
        time.sleep(0.2)
    with open(lines_path, encoding="utf-8", errors="replace") as written:
        lines = written.read().splitlines()
    os.unlink(lines_path)
    return lines, highest, stopped


def measure(binary, filters, cap, seconds, jobs):
    """Every line of the filters, and the programs stopped, each with why."""
    units = []
    for filter_ in filters:
        path = os.path.join(TESTS, filter_)
        program = not os.path.isdir(path) or os.path.isfile(os.path.join(path, "main.lus"))
        units.append((filter_ if program else filter_ + "/", filter_, program))
    lines, stopped = [], {}

    def one(unit):
        filter_, name, program = unit
        found, highest, why = run(binary, filter_, cap, seconds)
        print(f"  {name}: {highest >> 20} MB" + (f", stopped {why}" if why else ""),
              file=sys.stderr, flush=True)
        if why is None:
            return found, {}
        if program:
            return [], {name: why}
        alone = [(program_name, program_name, True)
                 for program_name in programs_under(os.path.join(TESTS, name), name + "/")]
        found, halted = [], {}
        for result in ThreadPoolExecutor(1).map(one, alone):
            found += result[0]
            halted.update(result[1])
        return found, halted

    with ThreadPoolExecutor(jobs) as pool:
        for found, halted in pool.map(one, units):
            lines += found
            stopped.update(halted)
    return lines, stopped


def tabulate(lines, stopped):
    first = {}
    for line in lines:
        fields = line.split("\t")
        if len(fields) != 6:
            continue
        file = os.path.relpath(os.path.normpath(fields[0]), REPOSITORY)
        said = {field.split(": ", 1)[0]: field.split(": ", 1)[1] for field in fields[2:]}
        first.setdefault((file, fields[1]), said)
    rows = collections.Counter()
    apart, faults, ended = collections.Counter(), collections.Counter(), collections.Counter()
    for said in first.values():
        today, core = said["today"], said["core"]
        if core.startswith("apart "):
            rows["counted apart"] += 1
            apart[core[len("apart "):]] += 1
            continue
        stands = today == "stands"
        if core.startswith("stopped "):
            rows["refused with no fault" if stands else "today refuses, the core with no fault"] += 1
            ended[core.split(" ")[1]] += 1
        elif core == "stands":
            if not stands:
                rows["today refuses, the core stands"] += 1
            elif said["admitted"].startswith("no"):
                rows["frozen blocks the checker does not admit"] += 1
            elif said["terms"].startswith("differ"):
                rows["both stand, the terms part"] += 1
            else:
                rows["the same"] += 1
        elif stands:
            rows["refused by the core where today stands, with a fault"] += 1
            faults[core.split(" ")[0]] += 1
        else:
            place = lambda verdict: verdict.split(" at ", 1)[1] if " at " in verdict else None
            same = place(today) is not None and place(today) == place(core)
            rows["today refuses, the core at the same place" if same
                 else "today refuses, the core elsewhere"] += 1
    order = [
        "the same", "counted apart",
        "refused by the core where today stands, with a fault", "refused with no fault",
        "both stand, the terms part", "frozen blocks the checker does not admit",
        "today refuses, the core at the same place", "today refuses, the core elsewhere",
        "today refuses, the core stands", "today refuses, the core with no fault",
    ]
    print(f"| definitions | {len(first)} |\n|---|---|")
    for row in order:
        print(f"| {row} | {rows[row]} |")
    print(f"\nprograms stopped: {len(stopped)}")
    for name, why in sorted(stopped.items()):
        print(f"- {name}: {why}")
    for title, counter in [("counted apart the most", apart),
                           ("the core's faults where today stands", faults),
                           ("how a run with no fault ended", ended)]:
        print(f"\n{title}: " + ", ".join(f"{form} ({count})" for form, count in counter.most_common(12)))


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--cap", type=float, default=4, help="memory of one process, in GB")
    parser.add_argument("--seconds", type=int, default=900, help="time of one process")
    parser.add_argument("--jobs", type=int, default=3, help="processes at once")
    parser.add_argument("--keep", help="write every line of the measure to this file")
    parser.add_argument("filters", nargs="*")
    arguments = parser.parse_args()
    filters = arguments.filters or [
        entry for entry in sorted(os.listdir(TESTS))
        if os.path.isdir(os.path.join(TESTS, entry)) and entry not in ("syntax", "meetings")
    ]
    binary = test_binary()
    lines, stopped = measure(binary, filters, int(arguments.cap * (1 << 30)),
                             arguments.seconds, arguments.jobs)
    if arguments.keep:
        with open(arguments.keep, "w", encoding="utf-8") as kept:
            kept.write("\n".join(lines) + "\n")
    tabulate(lines, stopped)


main()
