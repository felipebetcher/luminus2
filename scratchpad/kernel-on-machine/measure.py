#!/usr/bin/env python3
"""The measure of the elaborator's core (design.md, The measure).

    python3 -I scratchpad/kernel-on-machine/measure.py [--cap GB]
        [--seconds S] [--jobs N] [--seeds A,B] [--definition NAME]
        [--keep FILE] [--compare [--base FILE] [--tip FILE]] [FILTER]...

Runs the net `measure` of the programs (`luminus_cli/tests/measure/`):
the library is measured once, and each program over it; the core runs
beside today's elaborator on each block, in the engine's order and in an
order drawn from each seed. The fields of a line are said at
`measure_lines` (`luminus_cli/src/check.rs`); a mention of another
block's member is written as a file writes it, or by its module, the
same in every run.

What it measures:

    measure.py                                # everything, about two minutes
    measure.py --definition map               # the blocks with a statement `map`
    measure.py core/ data/lists.lus library   # folders of tests/, a program, the library

A filter is `library`, a folder of tests/ or a program, as the net names
it; with none, the library and every folder but syntax/. zsh does not
split an unquoted variable: `measure.py $filters` with `filters="a b"`
passes one filter, `a b`; write `${=filters}`. `--keep FILE` writes the
run's lines; with `--definition` or a filter, it keeps only what was
measured.

`--compare` compares two runs definition by definition: which moved to a
better row and which to a worse, the differences between orders of each,
and each definition that stood or was the same at the base and does
worse at the tip. The tip is `--tip FILE`, a file `--keep` wrote, or
else a run now, with the filters given. The base is `--base FILE`, or
`--base COMMIT`, or else the run of the last commit of
`origin/explore/one-store` that the worktree's head holds: what the
branch merged, however `one-store` moved since. That run is kept in a
cache outside git,
`$XDG_CACHE_HOME/luminus/measure/`, by default `~/.cache/luminus/measure/`,
one file for each commit, named by its SHA and by a digest of this
script and the seeds: a commit or a change of this script makes a new
entry, and the old one is never read again. A commit not yet in the
cache is measured once, in a worktree of the cache (`worktree/`), under
a lock, so every worktree on the machine reads it after. A whole run of
a clean commit of `origin/explore/one-store`, as above with no filter,
is kept there too.

The library runs in a process of its own, and one folder of tests/ to a
process, each on one thread, four at once, and under a cap on its memory
and its time. A folder
whose process passes either runs again one program to a process, and a
program that passes it alone is reported stopped, with no line. The cost
of a process is the kernel's count of the instructions it ran and the
most bytes it held at once on the heap, as the program asked for them,
which the net counts and writes (`measure/mod.rs`). Two runs of the same
sources agree within 0.2% in instructions and within a few kilobytes in
the heap, whatever else the machine runs and from whichever worktree.
The kernel's peak footprint is not the measure: it also counts what the
system's allocator keeps of freed memory, which follows the machine's
state, and runs of one binary side by side differed by 40%. The time
changes with the machine's load, and is only the bound, as the
footprint is for the cap. A process runs on one thread so that its heap
is the same in every run: on two, the most is of whichever blocks the
threads happen to hold at once. `--compare` gives the cost of each
process both runs ran alike, where it moved.

A definition is a statement, by its file and where it begins; one seen
by several processes (a module of the library) is counted once. Its row
is read off its line in the engine's order, and each definition falls in
exactly one: a line whose fields fit no row stops the script. The core
stands on a definition only where it places no error on it and the
checker admits the block it froze; where it places none and the block is
not admitted, the row says why. Then each
order drawn is compared with the engine's: what the core says (its fault
and its place), whether the checker admits what it froze, and the terms
it froze. A difference is a finding: the core gives one verdict in every
order, so a run whose tip differs between orders ends the script with
status 1, whatever its base shows, and no work lands on it.

A line also says the most bytes its block held at once beyond those
live before it (`held`, the same on each line of a block), which says
where the heap of a process went. `--compare` lists the definitions
whose block held more or less by over 1 MB and 5%.
"""

import argparse
import collections
import ctypes
import fcntl
import hashlib
import importlib.util
import os
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

ROUND = os.path.dirname(os.path.abspath(__file__))
REPOSITORY = os.path.dirname(os.path.dirname(ROUND))
CACHE = os.path.join(os.environ.get("XDG_CACHE_HOME") or os.path.expanduser("~/.cache"),
                     "luminus", "measure")
# The branch whose commits the cache keeps, and the parts of a worktree
# a run reads.
BASE = "origin/explore/one-store"
READ = ["compiler", "tests", "library"]
# The kernel's account of a process, read as `compiler/capped.py` reads it.
CAPPED = importlib.util.module_from_spec(importlib.util.spec_from_file_location(
    "capped", os.path.join(REPOSITORY, "compiler", "capped.py")))
CAPPED.__spec__.loader.exec_module(CAPPED)
usage = CAPPED.usage
LIBC = ctypes.CDLL(None, use_errno=True)
# Of <sys/wait.h>, as on macOS.
P_PID, WNOHANG, WEXITED, WNOWAIT = 1, 0x01, 0x04, 0x20

FIELDS = ["file", "begins", "name", "order", "steps", "today", "core", "admitted", "terms",
          "engine's order", "held"]

# The rows of the table, in the order printed. A definition's row is read
# off its line in the engine's order by `row`.
ROWS = [
    "the same",
    "counted apart",
    "the core stopped at its bound of steps",
    "the core ends with no verdict",
    "the core panicked",
    "today stands, the core refuses",
    "today stands, the core's block is refused beside it",
    "today stands, the core's block is refused at no member",
    "today stands, the core froze no block",
    "today stands, the checker refuses what the core froze",
    "today stands, an older line: the core's block is not admitted",
    "both stand, today froze no block",
    "both stand, the terms part",
    "today refuses, the core at the same place",
    "today refuses, the core elsewhere",
    "today refuses, the core's block is not admitted",
    "today refuses, the core stands",
]

# What the core says of a definition with no error on it whose block is
# not admitted (`measure_lines`), and its row where today stands.
UNADMITTED = {
    "unadmitted, refused beside it": "today stands, the core's block is refused beside it",
    "unadmitted, refused at no member": "today stands, the core's block is refused at no member",
    "unadmitted, froze no block": "today stands, the core froze no block",
    "unadmitted by the checker": "today stands, the checker refuses what the core froze",
    "unadmitted, an older line": "today stands, an older line: the core's block is not admitted",
}


def test_binary(root):
    """Builds the programs net of the worktree `root` and gives its path."""
    environment = dict(os.environ, CARGO_BUILD_JOBS=os.environ.get("CARGO_BUILD_JOBS", "4"))
    built = subprocess.run(
        ["cargo", "test", "-p", "luminus_cli", "--test", "programs", "--no-run"],
        cwd=os.path.join(root, "compiler"), env=environment, capture_output=True, text=True,
    )
    found = re.search(r"Executable tests/programs.rs \((.*)\)", built.stderr)
    if built.returncode != 0 or not found:
        sys.exit(built.stderr)
    return os.path.join(root, "compiler", found.group(1))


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


def ended(pid):
    """Whether the child `pid` has ended. It is left to be reaped, so the
    kernel's account of it can still be read."""
    found = ctypes.create_string_buffer(128)  # a siginfo_t, whose si_pid is at 12
    if LIBC.waitid(P_PID, pid, found, WEXITED | WNOHANG | WNOWAIT) != 0:
        raise OSError(ctypes.get_errno(), f"waitid of {pid}")
    return int.from_bytes(found.raw[12:16], "little") != 0


def run(root, binary, filter_, asked, cap, seconds):
    """Runs the net of the worktree `root` on one filter: its lines, each
    file relative to `root`, its cost, why it was stopped (None where it
    ended), and what it wrote where it failed. Its process and its file of
    lines go with it, however the script ends.

    The cost is the kernel's count of the instructions the process ran,
    read once it ended, and the most bytes it held on the heap, which the
    net writes last (`# heap BYTES`), or None where the net of an older
    commit writes none. Both are nearly the same in every run, whatever
    else the machine runs; its time is not, and is only a bound. The cap
    on memory reads the kernel's footprint as the process runs."""
    with tempfile.NamedTemporaryFile(prefix="measure-", suffix=".txt", delete=False) as out:
        lines_path = out.name
    environment = dict(os.environ, LUMINUS_THREADS="1")
    try:
        with tempfile.TemporaryFile(mode="w+") as errors:
            process = subprocess.Popen(
                [binary, "net=measure", f"measure={lines_path}", *asked, filter_],
                cwd=os.path.join(root, "compiler"), env=environment,
                stdout=subprocess.DEVNULL, stderr=errors)
            started, stopped, cost = time.monotonic(), None, None
            try:
                while not ended(process.pid):
                    now = usage(process.pid)
                    if now and now.phys_footprint > cap:
                        stopped = f"past {cap / (1 << 30):g} GB"
                    elif time.monotonic() - started > seconds:
                        stopped = f"past {seconds} s"
                    if stopped:
                        break
                    time.sleep(0.1)
                else:
                    end = usage(process.pid)
                    cost = (end.instructions, None) if end else None
            finally:
                if process.poll() is None:
                    process.kill()
                process.wait()
            errors.seek(0)
            failed = errors.read() if process.returncode != 0 and not stopped else ""
        lines = []
        with open(lines_path, encoding="utf-8", errors="replace") as written:
            for line in written.read().splitlines():
                if line.startswith("# heap "):
                    cost = cost and (cost[0], int(line[len("# heap "):]))
                else:
                    lines.append(relative(line, root))
    finally:
        os.unlink(lines_path)
    return lines, cost, stopped, failed


def relative(line, root):
    """A line with its file relative to `root`, so two worktrees write it
    alike."""
    file, _, rest = line.partition("\t")
    return os.path.relpath(os.path.normpath(file), root) + "\t" + rest


def measure(root, filters, asked, cap, seconds, jobs):
    """Every line of the filters in the worktree `root`, the programs
    stopped, each with why, what the runs that failed wrote, and the cost
    of each process (`run`), by the program or folder it ran."""
    tests = os.path.join(root, "tests")
    binary = test_binary(root)
    units = []
    for filter_ in filters:
        path = os.path.join(tests, filter_)
        program = filter_ == "library" or not os.path.isdir(path) \
            or os.path.isfile(os.path.join(path, "main.lus"))
        units.append((filter_ if program else filter_.rstrip("/") + "/", filter_, program))

    def one(unit):
        filter_, name, program = unit
        found, cost, why, failed = run(root, binary, filter_, asked, cap, seconds)
        print(f"  {name}: " + (f"stopped {why}" if why else shown_cost(cost)),
              file=sys.stderr, flush=True)
        if why is None:
            return found, {}, [failed] if failed else [], {name: cost} if cost else {}
        if program:
            return [], {name: why}, [], {}
        alone = [(program_name, program_name, True) for program_name in
                 programs_under(os.path.join(tests, name.rstrip("/")), name.rstrip("/") + "/")]
        found, halted, failures, costs = [], {}, [], {}
        for more, stopped, failed, paid in map(one, alone):
            found += more
            halted.update(stopped)
            failures += failed
            costs.update(paid)
        return found, halted, failures, costs

    lines, stopped, failures, costs = [], {}, [], {}
    with ThreadPoolExecutor(jobs) as pool:
        for found, halted, failed, paid in pool.map(one, units):
            lines += found
            stopped.update(halted)
            failures += failed
            costs.update(paid)
    return lines, stopped, failures, costs


def megabytes(heap):
    return "-" if heap is None else f"{heap / (1 << 20):.1f}"


def shown_cost(cost):
    instructions, heap = cost
    return f"{instructions / 1e9:.3f} G instructions, {megabytes(heap)} MB of heap at most"


def parse(line):
    """A line as a dictionary of its fields."""
    values = line.split("\t")
    if len(values) == len(FIELDS) - 1:  # the net of an older commit
        values.append("held: -")
    if len(values) != len(FIELDS):
        raise ValueError(f"a line of {len(values)} fields: {line}")
    said = {"file": values[0], "begins": int(values[1]), "name": values[2]}
    for field, value in zip(FIELDS[3:], values[3:]):
        label, _, value = value.partition(": ")
        if label != field:
            raise ValueError(f"the field {field} is written {label}: {line}")
        said[field] = value
    said["steps"] = int(said["steps"])
    said["held"] = None if said["held"] == "-" else int(said["held"])
    # A commit before `Unadmitted` wrote `stands` where no error was placed
    # on a definition, its block admitted or not. A statement that makes
    # no member has its terms compared, so `-` in both is a member whose
    # block the core refused or froze none of, which that line cannot
    # tell apart.
    if said["core"] == "stands" and said["admitted"].startswith("no "):
        said["core"] = "unadmitted by the checker"
    elif said["core"] == "stands" and said["admitted"] == "-" and said["terms"] == "-":
        said["core"] = "unadmitted, an older line"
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
    if core in UNADMITTED:
        return UNADMITTED[core] if stands else "today refuses, the core's block is not admitted"
    if core != "stands":
        if stands:
            return "today stands, the core refuses"
        same = place(today) is not None and place(today) == place(core)
        return "today refuses, the core at the same place" if same \
            else "today refuses, the core elsewhere"
    if not stands:
        return "today refuses, the core stands"
    # The core stands only where the checker admits its block; a statement
    # that makes no member freezes no block, and its terms are the names
    # it binds.
    if admitted != "yes" and not (admitted == "-" and terms != "-"):
        raise ValueError(f"the core stands where admitted is {admitted}: {said}")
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


def definitions(lines):
    """The lines of each definition, by its file and where it begins, and
    by order."""
    found = {}
    for line in lines:
        said = parse(line)
        orders = found.setdefault((said["file"], said["begins"]), {})
        orders.setdefault(said["order"], said)
    for (file, begins), orders in found.items():
        if "engine" not in orders:
            raise ValueError(f"no line in the engine's order: {file} at {begins}")
    return found


def tabulate(run, seeds):
    lines, stopped, failures, costs = run
    measured = definitions(lines)
    rows = collections.Counter()
    apart, faults, ended = collections.Counter(), collections.Counter(), collections.Counter()
    found, most_steps, most_held = [], [], []
    for (file, begins), orders in sorted(measured.items()):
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
        if said["held"] is not None:
            most_held.append((said["held"], file, said["name"]))
        for order, what in differences(orders):
            found.append((file, begins, said["name"], order, what))
    print(f"orders: the engine's, and drawn from the seeds {', '.join(map(str, seeds)) or 'none'}\n")
    print(f"| definitions | {len(measured)} |\n|---|---|")
    for name in ROWS:
        print(f"| {name} | {rows[name]} |")
    assert sum(rows.values()) == len(measured)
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
    most_held.sort(reverse=True)
    if most_held:
        print("the most held by a block: " + ", ".join(
            f"{name or '-'} in {file} ({megabytes(held)} MB)" for held, file, name in most_held[:5]))
    if costs:
        print(f"\nthe processes: {shown_cost(total(costs))}; the most: " + ", ".join(
            f"{name} ({shown_cost(cost)})" for name, cost in
            sorted(costs.items(), key=lambda item: -item[1][0])[:5]))
    return len(found)


def total(costs):
    """The instructions of every process, and the most heap of one, None
    where a process has none."""
    heaps = [heap for _, heap in costs.values()]
    return (sum(instructions for instructions, _ in costs.values()),
            None if None in heaps else max(heaps))


# How near a row is to the same verdict and the same terms as today's:
# a move to a lower tier is better, to a higher one worse, and within a
# tier sideways.
TIERS = {
    "the same": 0,
    "today refuses, the core at the same place": 0,
    "both stand, today froze no block": 1,
    "both stand, the terms part": 1,
    "today refuses, the core elsewhere": 1,
    "today refuses, the core's block is not admitted": 1,
    "today stands, the core refuses": 2,
    "today stands, the core's block is refused beside it": 2,
    "today stands, the core's block is refused at no member": 2,
    "today stands, the core froze no block": 2,
    "today stands, the checker refuses what the core froze": 2,
    "today stands, an older line: the core's block is not admitted": 2,
    "today refuses, the core stands": 2,
    "counted apart": 3,
    "the core ends with no verdict": 3,
    "the core stopped at its bound of steps": 3,
    "the core panicked": 3,
}
assert set(TIERS) == set(ROWS)


def by_name(measured):
    """The definitions of a run by what names them in both runs: their
    file, their name and how many of that name stand before them in the
    file. Where a definition begins moves with every edit above it."""
    named, seen = {}, collections.Counter()
    for (file, begins), orders in sorted(measured.items()):
        name = orders["engine"]["name"]
        named[(file, name, seen[(file, name)])] = orders
        seen[(file, name)] += 1
    return named


def shown(key):
    file, name, occurrence = key
    return f"{file} ({name or '-'}{f', #{occurrence + 1}' if occurrence else ''})"


def compare(base, tip, partial):
    """Says how the tip moved from the base, definition by definition.
    Where the tip measured a part (`partial`), the base is read on the
    definitions the tip measured."""
    (base_lines, base_stopped, _, base_costs), (tip_lines, tip_stopped, tip_failures, tip_costs) = \
        base, tip
    before, after = by_name(definitions(base_lines)), by_name(definitions(tip_lines))
    if partial:
        before = {key: orders for key, orders in before.items() if key in after}
    common = sorted(set(before) & set(after))
    rows_before = collections.Counter(row(before[key]["engine"]) for key in before)
    rows_after = collections.Counter(row(after[key]["engine"]) for key in after)
    print(f"| row | base | tip |\n|---|---|---|\n| definitions | {len(before)} | {len(after)} |")
    for name in ROWS:
        print(f"| {name} | {rows_before[name]} | {rows_after[name]} |")
    moves = {"better": [], "worse": [], "sideways": []}
    for key in common:
        was, now = row(before[key]["engine"]), row(after[key]["engine"])
        if was != now:
            tier = TIERS[now] - TIERS[was]
            moves["better" if tier < 0 else "worse" if tier > 0 else "sideways"].append(
                (key, was, now))
    for how in ("better", "worse", "sideways"):
        print(f"\nmoved {how}: {len(moves[how])}")
        for key, was, now in moves[how]:
            print(f"- {shown(key)}: {was} -> {now}")

    def found(measured):
        return {(key, order, what) for key, orders in measured.items()
                for order, what in differences(orders)}
    found_before, found_after = found(before), found(after)
    print(f"\ndifferences between orders: base {len(found_before)}, tip {len(found_after)}")
    for title, which in [("new at the tip", found_after - found_before),
                         ("gone at the tip", found_before - found_after)]:
        print(f"{title}: {len(which)}")
        for key, order, what in sorted(which):
            print(f"- {shown(key)}, {order}: {what}")

    worse = []
    for key in common:
        was, now = before[key]["engine"], after[key]["engine"]
        if not (row(was) == "the same" or was["core"] == "stands"):
            continue
        why = []
        if TIERS[row(now)] > TIERS[row(was)]:
            why.append(f"{row(was)} -> {row(now)}")
        elif was["core"] == "stands" and now["core"] != "stands":
            why.append(f"the core {now['core']}")
        new = {(order, what) for order, what in differences(after[key])} - \
            {(order, what) for order, what in differences(before[key])}
        why += [f"{order}: {what}" for order, what in sorted(new)]
        if why:
            worse.append((key, why))
    print(f"\nstood or the same at the base, worse at the tip: {len(worse)}")
    for key, why in worse:
        print(f"- {shown(key)}: " + "; ".join(why))

    held = [(key, before[key]["engine"]["held"], after[key]["engine"]["held"]) for key in common]
    held = [(key, was, now) for key, was, now in held if was is not None and now is not None
            and abs(now - was) > max(1 << 20, was / 20)]
    print(f"\nheld by the block more or less by over 1 MB and 5%: {len(held)}")
    for key, was, now in sorted(held, key=lambda item: -abs(item[2] - item[1])):
        print(f"- {shown(key)}: {megabytes(was)} -> {megabytes(now)} MB")

    for title, which in [("only at the base", set(before) - set(after)),
                         ("only at the tip", set(after) - set(before))]:
        if which:
            print(f"\n{title}: {len(which)}")
            for key in sorted(which):
                print(f"- {shown(key)}")
    for title, stopped in [("stopped at the base", base_stopped), ("stopped at the tip", tip_stopped)]:
        if stopped:
            print(f"\n{title}: " + ", ".join(f"{name} ({why})" for name, why in sorted(stopped.items())))
    if tip_failures:
        print(f"\nruns of the tip that failed: {len(tip_failures)}")
    compare_costs(base_costs, tip_costs)
    return len(found_after)


def compare_costs(base, tip):
    """The cost of each process both runs ran alike: its instructions and
    its heap at the base and at the tip, where either moved by more than
    1%, and the total of them all. Two runs of one commit differ by up to
    0.2% in instructions and a few kilobytes in heap. A heap one run
    has not (`run`) is not compared. A run of a part with `--definition`
    keeps no cost: its processes ran other blocks than the base's."""
    common = sorted(set(base) & set(tip))
    if not common:
        return

    def heap_moved(was, now):
        return was is not None and now is not None and abs(now - was) > was / 100
    moved = [name for name in common
             if abs(tip[name][0] - base[name][0]) > base[name][0] / 100
             or heap_moved(base[name][1], tip[name][1])]
    print(f"\nthe cost of the processes both ran, {len(common)}: instructions "
          f"{ratio(total({n: base[n] for n in common})[0], total({n: tip[n] for n in common})[0])}; "
          f"moved: {len(moved)}")
    if moved:
        print("| process | G instructions, base | tip | tip / base | MB of heap, base | tip |\n"
              "|---|---|---|---|---|---|")
        for name in sorted(moved, key=lambda n: -abs(tip[n][0] - base[n][0])):
            (was, was_heap), (now, now_heap) = base[name], tip[name]
            print(f"| {name} | {was / 1e9:.3f} | {now / 1e9:.3f} | {now / was:.3f} | "
                  f"{megabytes(was_heap)} | {megabytes(now_heap)} |")


def ratio(was, now):
    return f"{was / 1e9:.3f} G at the base, {now / 1e9:.3f} G at the tip ({now / was:.3f})"


def write(path, run, partial):
    """Writes a run: `# part` where it measured a part, a line
    `# stopped NAME: WHY` for each program stopped, a line
    `# cost NAME INSTRUCTIONS heap BYTES` for each process, `heap -` where
    it has none, then its lines."""
    lines, stopped, _, costs = run
    with open(path, "w", encoding="utf-8") as kept:
        if partial:
            kept.write("# part\n")
        for name, why in sorted(stopped.items()):
            kept.write(f"# stopped {name}: {why}\n")
        for name, (instructions, heap) in sorted(costs.items()):
            kept.write(f"# cost {name}\t{instructions}\theap {'-' if heap is None else heap}\n")
        kept.write("".join(line + "\n" for line in lines))


def read(path):
    """A run as `write` wrote it, and whether it measured a part. A cost
    written before the heap was counted holds the kernel's footprint,
    which is read as no heap."""
    lines, stopped, costs, partial = [], {}, {}, False
    with open(path, encoding="utf-8") as kept:
        for line in kept.read().splitlines():
            if line == "# part":
                partial = True
            elif line.startswith("# stopped "):
                name, _, why = line[len("# stopped "):].partition(": ")
                stopped[name] = why
            elif line.startswith("# cost "):
                name, instructions, heap = line[len("# cost "):].split("\t")
                heap = heap[len("heap "):] if heap.startswith("heap ") else "-"
                costs[name] = (int(instructions), None if heap == "-" else int(heap))
            elif line:
                lines.append(line)
    return (lines, stopped, [], costs), partial


def git(*arguments, at=REPOSITORY):
    return subprocess.run(["git", "-C", at, *arguments], check=True, capture_output=True,
                          text=True).stdout.strip()


def every_filter(root):
    tests = os.path.join(root, "tests")
    return ["library"] + [entry for entry in sorted(os.listdir(tests))
                          if os.path.isdir(os.path.join(tests, entry)) and entry != "syntax"]


def cached(commit, seeds):
    """Where the cache keeps the whole run of a commit: by the commit and
    a digest of this script and the seeds, so a change of either is a new
    entry."""
    with open(__file__, "rb") as script:
        digest = hashlib.sha256(script.read() + repr(seeds).encode()).hexdigest()[:12]
    return os.path.join(CACHE, f"{commit}-{digest}.lines")


def keeps(seeds):
    """Where the cache would keep this worktree's whole run: none unless
    its head is a commit of `BASE` and what a run reads is as committed."""
    head = git("rev-parse", "HEAD")
    on_base = subprocess.run(["git", "-C", REPOSITORY, "merge-base", "--is-ancestor", head, BASE],
                             capture_output=True).returncode == 0
    if not on_base or git("status", "--porcelain", "--", *READ):
        return None
    return cached(head, seeds)


def base_run(commit, seeds, asked, cap, seconds, jobs):
    """The whole run of `commit`: read from the cache, or measured once in
    the cache's worktree, under a lock, and kept."""
    path = cached(commit, seeds)
    os.makedirs(CACHE, exist_ok=True)
    with open(os.path.join(CACHE, "lock"), "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not os.path.exists(path):
            worktree = os.path.join(CACHE, "worktree")
            print(f"measuring {commit[:12]} in {worktree}", file=sys.stderr, flush=True)
            if not os.path.isdir(worktree):
                git("worktree", "add", "--detach", worktree, commit)
            else:
                git("checkout", "--detach", "--force", commit, at=worktree)
            run = measure(worktree, every_filter(worktree), asked, cap, seconds, jobs)
            write(path + ".writing", run, False)
            os.replace(path + ".writing", path)
    print(f"base: {commit[:12]}, {path}", file=sys.stderr, flush=True)
    return read(path)[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--cap", type=float, default=4, help="memory of one process, in GB")
    parser.add_argument("--seconds", type=int, default=600, help="time of one process")
    parser.add_argument("--jobs", type=int, default=4, help="processes at once")
    parser.add_argument("--seeds", default="7,1013",
                        help="the seeds of the orders drawn, apart by commas")
    parser.add_argument("--definition", help="measure only the blocks with a statement of this name")
    parser.add_argument("--keep", help="write the lines of the measure to this file")
    parser.add_argument("--compare", action="store_true",
                        help="compare the tip with the base, definition by definition")
    parser.add_argument("--base", help="with --compare: the base, a file --keep wrote or a commit")
    parser.add_argument("--tip", help="with --compare: the tip, a file --keep wrote")
    parser.add_argument("filters", nargs="*")
    arguments = parser.parse_args()
    if (arguments.base or arguments.tip) and not arguments.compare:
        parser.error("--base and --tip go with --compare")
    seeds = [int(seed) for seed in arguments.seeds.split(",") if seed]
    asked = [f"seeds={','.join(map(str, seeds))}"]
    if arguments.definition:
        asked.append(f"definition={arguments.definition}")
    cap = int(arguments.cap * (1 << 30))
    partial = bool(arguments.filters or arguments.definition)
    if arguments.tip:
        tip, partial = read(arguments.tip)
    else:
        tip = measure(REPOSITORY, arguments.filters or every_filter(REPOSITORY), asked, cap,
                      arguments.seconds, arguments.jobs)
        if arguments.definition:
            tip = tip[:3] + ({},)
        if arguments.keep:
            write(arguments.keep, tip, partial)
        kept = None if partial else keeps(seeds)
        if kept and not os.path.exists(kept):
            os.makedirs(CACHE, exist_ok=True)
            write(kept, tip, False)
    if not arguments.compare:
        differing = tabulate(tip, seeds)
    else:
        if arguments.base and os.path.isfile(arguments.base):
            base = read(arguments.base)[0]
        else:
            commit = git("rev-parse", "--verify", f"{arguments.base}^{{commit}}") \
                if arguments.base else git("merge-base", "HEAD", BASE)
            base = base_run(commit, seeds, asked[:1], cap, arguments.seconds, arguments.jobs)
        differing = compare(base, tip, partial)
    if differing:
        sys.exit(f"\nthe tip differs between orders in {differing}: no work lands on it")


if __name__ == "__main__":
    main()
