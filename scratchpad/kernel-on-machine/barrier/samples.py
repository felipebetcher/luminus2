#!/usr/bin/env python3
"""Runs the samples of one-order.md, one definition to a process.

    LUMINUS_COMPILER=COMPILER python3 -I samples.py BINARY LIST OUT
        [--seeds A,B] [--jobs N] [--env K=V]...

BINARY is the test binary of `programs` (`luminus_cli`), COMPILER the
folder `compiler/` it runs in. `capped.py` beside this script is the one of
`origin/explore/engine-rust`, which takes `--seconds`.

Each line of LIST is `PROGRAM<TAB>DEFINITION` (`*` for every definition),
run under a limit of 60 s and 4 GB. OUT gets one JSON object per line of
LIST: the measure's lines for the definition, the core's counts of each
run (`barrier-core`), the trace (`barrier-trace`), and how the process
ended.
"""

import json
import os
import signal
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def one(binary, program, definition, seeds, env, capped):
    with tempfile.NamedTemporaryFile(suffix=".tsv", delete=False) as out:
        lines_file = out.name
    arguments = ["python3", "-I", capped, "--seconds", "60", binary, "net=measure",
                 f"measure={lines_file}"]
    if seeds:
        arguments.append(f"seeds={seeds}")
    if definition != "*":
        arguments.append(f"definition={definition}")
    arguments.append(program.removesuffix(".lus"))
    process = subprocess.Popen(arguments, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE, text=True, start_new_session=True,
                               cwd=env["LUMINUS_CWD"])
    try:
        stdout, stderr = process.communicate(timeout=90)
        ended = "exit %d" % process.returncode
        if process.returncode == 124:
            ended = "timeout"
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        stdout, stderr = process.communicate()
        ended = "timeout"
    if "capped.py: killed" in stderr:
        ended = "capped"
    with open(lines_file) as read:
        measured = read.read().splitlines()
    os.unlink(lines_file)
    rows = []
    heap = None
    for line in measured:
        if line.startswith("# heap"):
            heap = int(line.split()[2])
            continue
        fields = line.split("\t")
        row = {"file": fields[0], "name": fields[2]}
        for field in fields[3:]:
            key, _, value = field.partition(": ")
            row[key] = value
        if definition == "*" or row["name"] == definition:
            rows.append(row)
    counts = [line for line in stderr.splitlines() if line.startswith("barrier-core")]
    traces = [line for line in stderr.splitlines() if line.startswith("barrier-trace")]
    panics = [line for line in stderr.splitlines() if "panicked" in line][:3]
    return {"program": program, "definition": definition, "ended": ended, "rows": rows,
            "heap": heap, "counts": counts, "traces": traces[:200], "panics": panics}


def main():
    arguments = sys.argv[1:]
    binary, listed, out = arguments[:3]
    rest = arguments[3:]
    seeds, jobs, env = "", 3, dict(os.environ)
    while rest:
        option = rest.pop(0)
        if option == "--seeds":
            seeds = rest.pop(0)
        elif option == "--jobs":
            jobs = int(rest.pop(0))
        elif option == "--env":
            key, _, value = rest.pop(0).partition("=")
            env[key] = value
    env["LUMINUS_THREADS"] = "1"
    compiler = env.get("LUMINUS_COMPILER")
    env["LUMINUS_CWD"] = compiler
    capped = os.path.join(os.path.dirname(os.path.abspath(__file__)), "capped.py")
    pairs = [line.split("\t") for line in open(listed).read().splitlines() if line.strip()]
    with ThreadPoolExecutor(jobs) as pool, open(out, "w") as written:
        for result in pool.map(lambda pair: one(binary, pair[0], pair[1], seeds, env, capped),
                               pairs):
            written.write(json.dumps(result) + "\n")
            written.flush()


if __name__ == "__main__":
    main()
