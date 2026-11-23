#!/usr/bin/env python3
"""The measure of the elaborator's core (design.md, The measure).

    python3 -I scratchpad/kernel-on-machine/measure.py [--cap GB]
        [--seconds S] [--jobs N] [--seeds A,B] [--definition NAME]
        [--keep FILE] [FILTER]...

Runs the net `measure` of the programs (`luminus_cli/tests/measure/`):
the library is measured once, and each program over it; the core runs
beside today's elaborator on each block, in the engine's order and in an
order drawn from each seed. The fields of a line are said at
`measure_lines` (`luminus_cli/src/check.rs`).

The library runs in a process of its own, and one folder of tests/ to a
process, each process under a cap on its memory and its time. A folder
whose process passes either runs again one program to a process, and a
program that passes it alone is reported stopped, with no line. A filter
is `library`, a folder of tests/ or a program, as the net names it; with
none, the library and every folder but syntax/, whose programs are read
and not checked. `--definition` measures only the blocks that hold a
statement of that name.

A definition is a statement, by its file and where it begins; one seen
by several processes (a module of the library) is counted once. Its row
is read off its line in the engine's order, and each definition falls in
exactly one: a line whose fields fit no row stops the script. Then each
order drawn is compared with the engine's: what the core says (its fault
and its place), whether the checker admits what it froze, and the terms
it froze. A difference is a finding: the core gives one verdict in every
order.
"""

import argparse
import collections
import ctypes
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
LIBPROC = ctypes.CDLL("libproc.dylib") if sys.platform == "darwin" else None

FIELDS = ["file", "begins", "name", "order", "steps", "today", "core", "admitted", "terms",
          "engine's order"]

# The rows of the table, in the order printed. A definition's row is read
# off its line in the engine's order by `row`.
ROWS = [
    "the same",
    "counted apart",
    "the core stopped at its bound of steps",
    "the core ends with no verdict",
    "the core panicked",
    "today stands, the core refuses",
    "both stand, the core froze no block",
    "both stand, today froze no block",
    "both stand, the checker refuses what the core froze",
    "both stand, the terms part",
    "today refuses, the core at the same place",
    "today refuses, the core elsewhere",
    "today refuses, the core stands",
]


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


class RusageInfo(ctypes.Structure):
    """`rusage_info_v2` of <sys/resource.h>, read by `proc_pid_rusage`."""
    _fields_ = [("uuid", ctypes.c_uint8 * 16)] + [(name, ctypes.c_uint64) for name in (
        "user_time", "system_time", "pkg_idle_wkups", "interrupt_wkups", "pageins",
        "wired_size", "resident_size", "phys_footprint", "proc_start_abstime",
        "proc_exit_abstime", "child_user_time", "child_system_time", "child_pkg_idle_wkups",
        "child_interrupt_wkups", "child_pageins", "child_elapsed_abstime", "diskio_bytesread",
        "diskio_byteswritten")]


def footprint_bytes(pid):
    """The memory a process holds. On macOS its physical footprint, which
    counts the pages the system compressed: the resident size leaves them
    out, so a process that grows under pressure stays small by it."""
    if sys.platform == "darwin":
        info = RusageInfo()
        if LIBPROC.proc_pid_rusage(pid, 2, ctypes.byref(info)) == 0:
            return info.phys_footprint
        return 0
    shown = subprocess.run(["ps", "-o", "rss=", "-p", str(pid)], capture_output=True, text=True)
    return int(shown.stdout.strip() or 0) * 1024


def run(binary, filter_, asked, cap, seconds):
    """Runs the net on one filter: its lines, the highest memory seen, why
    it was stopped (None where it ended), and what it wrote where it
    failed. Its process and its file of lines go with it, however the
    script ends."""
    with tempfile.NamedTemporaryFile(prefix="measure-", suffix=".txt", delete=False) as out:
        lines_path = out.name
    environment = dict(os.environ, LUMINUS_THREADS="2")
    try:
        with tempfile.TemporaryFile(mode="w+") as errors:
            process = subprocess.Popen(
                [binary, "net=measure", f"measure={lines_path}", *asked, filter_],
                cwd=COMPILER, env=environment, stdout=subprocess.DEVNULL, stderr=errors)
            started, highest, stopped = time.monotonic(), 0, None
            try:
                while process.poll() is None:
                    highest = max(highest, footprint_bytes(process.pid))
                    if highest > cap:
                        stopped = f"past {cap / (1 << 30):g} GB"
                    elif time.monotonic() - started > seconds:
                        stopped = f"past {seconds} s"
                    if stopped:
                        break
                    time.sleep(0.1)
            finally:
                if process.poll() is None:
                    process.kill()
                    process.wait()
            errors.seek(0)
            failed = errors.read() if process.returncode != 0 and not stopped else ""
        with open(lines_path, encoding="utf-8", errors="replace") as written:
            lines = written.read().splitlines()
    finally:
        os.unlink(lines_path)
    return lines, highest, stopped, failed


def measure(binary, filters, asked, cap, seconds, jobs):
    """Every line of the filters, the programs stopped, each with why, and
    what the runs that failed wrote."""
    units = []
    for filter_ in filters:
        path = os.path.join(TESTS, filter_)
        program = filter_ == "library" or not os.path.isdir(path) \
            or os.path.isfile(os.path.join(path, "main.lus"))
        units.append((filter_ if program else filter_.rstrip("/") + "/", filter_, program))

    def one(unit):
        filter_, name, program = unit
        found, highest, why, failed = run(binary, filter_, asked, cap, seconds)
        print(f"  {name}: {highest >> 20} MB" + (f", stopped {why}" if why else ""),
              file=sys.stderr, flush=True)
        if why is None:
            return found, {}, [failed] if failed else []
        if program:
            return [], {name: why}, []
        alone = [(program_name, program_name, True) for program_name in
                 programs_under(os.path.join(TESTS, name.rstrip("/")), name.rstrip("/") + "/")]
        found, halted, failures = [], {}, []
        for more, stopped, failed in map(one, alone):
            found += more
            halted.update(stopped)
            failures += failed
        return found, halted, failures

    lines, stopped, failures = [], {}, []
    with ThreadPoolExecutor(jobs) as pool:
        for found, halted, failed in pool.map(one, units):
            lines += found
            stopped.update(halted)
            failures += failed
    return lines, stopped, failures


def parse(line):
    """A line as a dictionary of its fields; the file relative to the
    repository."""
    values = line.split("\t")
    if len(values) != len(FIELDS):
        raise ValueError(f"a line of {len(values)} fields: {line}")
    said = {"file": os.path.relpath(os.path.normpath(values[0]), REPOSITORY),
            "begins": int(values[1]), "name": values[2]}
    for field, value in zip(FIELDS[3:], values[3:]):
        label, _, value = value.partition(": ")
        if label != field:
            raise ValueError(f"the field {field} is written {label}: {line}")
        said[field] = value
    said["steps"] = int(said["steps"])
    return said


def place(verdict):
    return verdict.split(" at ", 1)[1] if " at " in verdict else None


def row(said):
    """The row of a definition, by its line in the engine's order."""
    today, core, admitted, terms = said["today"], said["core"], said["admitted"], said["terms"]
    stands = today == "stands"
    if core.startswith("apart "):
        return "counted apart"
    if core == "bounded":
        return "the core stopped at its bound of steps"
    if core.startswith("stopped "):
        return "the core ends with no verdict"
    if core.startswith("panicked "):
        return "the core panicked"
    if core != "stands":
        if stands:
            return "today stands, the core refuses"
        same = place(today) is not None and place(today) == place(core)
        return "today refuses, the core at the same place" if same \
            else "today refuses, the core elsewhere"
    if not stands:
        return "today refuses, the core stands"
    if admitted == "-":
        return "both stand, the core froze no block"
    if admitted.startswith("no "):
        return "both stand, the checker refuses what the core froze"
    if admitted != "yes":
        raise ValueError(f"admitted is written {admitted}: {said}")
    if terms == "-":
        return "both stand, today froze no block"
    if terms.startswith("differ "):
        return "both stand, the terms part"
    if terms != "same":
        raise ValueError(f"terms are written {terms}: {said}")
    return "the same"


def kind(verdict):
    """What a verdict of the core is compared by across orders: its fault
    and its place, or that it stands, or the kind of its stop."""
    for stop in ("stopped", "bounded", "panicked"):
        if verdict.startswith(stop):
            return stop
    return verdict


def differences(orders):
    """How the orders drawn of one definition differ from the engine's:
    a list of (seed, what differs). A panic is always one. Beside it, a
    run stopped at its bound in one order and not in another is a stop,
    not a difference of verdicts."""
    engine = orders["engine"]
    found = []
    for order, said in orders.items():
        if order == "engine":
            continue
        if said["core"].startswith("panicked "):
            found.append((order, "panicked: " + said["core"][len("panicked "):]))
            continue
        if "bounded" in (engine["core"], said["core"]):
            continue
        what = []
        if kind(said["core"]) != kind(engine["core"]):
            what.append(f"core {engine['core']} / {said['core']}")
        if said["admitted"][:3] != engine["admitted"][:3]:
            what.append(f"admitted {engine['admitted'][:60]} / {said['admitted'][:60]}")
        against = said["engine's order"]
        if against.startswith("differ "):
            what.append("terms " + against[len("differ "):])
        if what:
            found.append((order, "; ".join(what)))
    return found


def tabulate(lines, stopped, failures, seeds):
    definitions = {}
    for line in lines:
        said = parse(line)
        orders = definitions.setdefault((said["file"], said["begins"]), {})
        orders.setdefault(said["order"], said)
    rows = collections.Counter()
    apart, faults, ended = collections.Counter(), collections.Counter(), collections.Counter()
    found, most_steps = [], []
    for (file, begins), orders in sorted(definitions.items()):
        if "engine" not in orders:
            raise ValueError(f"no line in the engine's order: {file} at {begins}")
        said = orders["engine"]
        its_row = row(said)
        rows[its_row] += 1
        if its_row == "counted apart":
            apart[said["core"][len("apart "):]] += 1
        elif its_row == "today stands, the core refuses":
            faults[said["core"].split(" ")[0]] += 1
        elif its_row == "the core ends with no verdict":
            ended[said["core"].split(" ")[1]] += 1
        most_steps.append((max(o["steps"] for o in orders.values()), file, said["name"]))
        for order, what in differences(orders):
            found.append((file, begins, said["name"], order, what))
    print(f"orders: the engine's, and drawn from the seeds {', '.join(map(str, seeds)) or 'none'}\n")
    print(f"| definitions | {len(definitions)} |\n|---|---|")
    for name in ROWS:
        print(f"| {name} | {rows[name]} |")
    assert sum(rows.values()) == len(definitions)
    print(f"\nprograms stopped: {len(stopped)}")
    for name, why in sorted(stopped.items()):
        print(f"- {name}: {why}")
    if failures:
        print(f"\nruns that failed: {len(failures)}")
        for failed in failures:
            print("  " + failed.strip().replace("\n", "\n  "))
    print(f"\ndifferences between orders: {len(found)}")
    for file, begins, name, order, what in found:
        print(f"- {file} at {begins} ({name}), {order}: {what}")
    for title, counter in [("counted apart the most", apart),
                           ("the core's faults where today stands", faults),
                           ("how a run with no verdict ended", ended)]:
        print(f"\n{title}: " + ", ".join(f"{form} ({count})" for form, count in counter.most_common(12)))
    most_steps.sort(reverse=True)
    print("\nthe most steps: " + ", ".join(f"{name or '-'} in {file} ({steps})"
                                         for steps, file, name in most_steps[:5]))


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--cap", type=float, default=4, help="memory of one process, in GB")
    parser.add_argument("--seconds", type=int, default=600, help="time of one process")
    parser.add_argument("--jobs", type=int, default=2, help="processes at once")
    parser.add_argument("--seeds", default="7,1013",
                        help="the seeds of the orders drawn, apart by commas")
    parser.add_argument("--definition", help="measure only the blocks with a statement of this name")
    parser.add_argument("--keep", help="write every line of the measure to this file")
    parser.add_argument("filters", nargs="*")
    arguments = parser.parse_args()
    seeds = [int(seed) for seed in arguments.seeds.split(",") if seed]
    filters = arguments.filters or ["library"] + [
        entry for entry in sorted(os.listdir(TESTS))
        if os.path.isdir(os.path.join(TESTS, entry)) and entry != "syntax"
    ]
    asked = [f"seeds={','.join(map(str, seeds))}"]
    if arguments.definition:
        asked.append(f"definition={arguments.definition}")
    binary = test_binary()
    lines, stopped, failures = measure(binary, filters, asked, int(arguments.cap * (1 << 30)),
                                       arguments.seconds, arguments.jobs)
    if arguments.keep:
        with open(arguments.keep, "w", encoding="utf-8") as kept:
            kept.write("\n".join(lines) + "\n")
    tabulate(lines, stopped, failures, seeds)


main()
