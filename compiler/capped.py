#!/usr/bin/env python3
"""Runs a command, and kills it where one of its processes holds too much.

    python3 -I compiler/capped.py [--cap GB] [--instructions N] [--seconds N] COMMAND [ARGUMENT]...

Every test or program run on this machine goes through this, so that no
run can take the machine's memory: each process the command starts,
however deep, is read every tenth of a second, and where one holds more
than the cap (4 GB unless given) the whole command is killed, which is
said on standard error, and the exit is 137. A run that reaches the cap
is a defect of the implementation, to be found in the code, never a run
to repeat with a larger cap.

With `--instructions` (`5e12`, say), the whole command is killed once its
processes together have retired that many instructions, said on standard
error, and the exit is 124. This is the budget of a batch of runs: the
count is the work done, which the machine's load does not move, where a
time grows with what else runs and kills a run the work did not end. A
process is read every tenth of a second, so one that ends between two
reads is counted as of its last read; the budget is a limit, not a
measure (`/usr/bin/time -l` gives a run's count exactly).

With `--seconds`, the whole command is killed past that many seconds,
said on standard error, and the exit is 124: a backstop for a run that
waits on nothing and retires no instruction. A limit kept by a wrapper
around the command (an alarm, a shell's `timeout`) stops the wrapper and
leaves the program running; this one stops every process under it.

What is read is the kernel's footprint of a process (`phys_footprint` of
`proc_pid_rusage`), which counts what is compressed or swapped too;
macOS does not enforce `ulimit -v`. The command stays in the caller's
process group, so whatever stops the caller stops it too.
"""

import ctypes
import os
import signal
import subprocess
import sys
import time

LIBPROC = ctypes.CDLL("libproc.dylib")
GB = 1 << 30


class RusageInfo(ctypes.Structure):
    """`rusage_info_v4` of <sys/resource.h>, read by `proc_pid_rusage`."""
    _fields_ = [("uuid", ctypes.c_uint8 * 16)] + [(name, ctypes.c_uint64) for name in (
        "user_time", "system_time", "pkg_idle_wkups", "interrupt_wkups", "pageins",
        "wired_size", "resident_size", "phys_footprint", "proc_start_abstime",
        "proc_exit_abstime", "child_user_time", "child_system_time", "child_pkg_idle_wkups",
        "child_interrupt_wkups", "child_pageins", "child_elapsed_abstime", "diskio_bytesread",
        "diskio_byteswritten", "cpu_time_qos_default", "cpu_time_qos_maintenance",
        "cpu_time_qos_background", "cpu_time_qos_utility", "cpu_time_qos_legacy",
        "cpu_time_qos_user_initiated", "cpu_time_qos_user_interactive", "billed_system_time",
        "serviced_system_time", "logical_writes", "lifetime_max_phys_footprint", "instructions",
        "cycles", "billed_energy", "serviced_energy", "interval_max_phys_footprint",
        "runnable_time")]


def usage(pid):
    """The kernel's account of a process, or None where it has none."""
    info = RusageInfo()
    return info if LIBPROC.proc_pid_rusage(pid, 4, ctypes.byref(info)) == 0 else None


def tree(root):
    """`root` and every process under it, read from `ps`."""
    listed = subprocess.run(["ps", "-Ao", "pid=,ppid="], capture_output=True, text=True).stdout
    children = {}
    for line in listed.splitlines():
        pid, parent = (int(field) for field in line.split())
        children.setdefault(parent, []).append(pid)
    found, left = [], [root]
    while left:
        pid = left.pop()
        found.append(pid)
        left.extend(children.get(pid, []))
    return found


def name(pid):
    return subprocess.run(["ps", "-o", "command=", "-p", str(pid)],
                          capture_output=True, text=True).stdout.strip()[:120]


def stop(process, code, reason):
    """Kills `process` and every process under it, says why, and exits."""
    print(f"capped.py: killed, {reason}", file=sys.stderr, flush=True)
    for each in reversed(tree(process.pid)):
        try:
            os.kill(each, signal.SIGKILL)
        except ProcessLookupError:
            pass
    process.wait()
    sys.exit(code)


def main():
    arguments = sys.argv[1:]
    cap = 4 * GB
    seconds = None
    budget = None
    while arguments[:1] in (["--cap"], ["--seconds"], ["--instructions"]):
        if arguments[0] == "--cap":
            cap = int(float(arguments[1]) * GB)
        elif arguments[0] == "--seconds":
            seconds = float(arguments[1])
        else:
            budget = float(arguments[1])
        arguments = arguments[2:]
    if not arguments:
        sys.exit(__doc__)
    started = time.monotonic()
    process = subprocess.Popen(arguments)
    # The instructions of each process at its last read, keyed by its pid
    # and its start, so that a pid used again is a process of its own.
    retired = {}
    while process.poll() is None:
        if seconds is not None and time.monotonic() - started > seconds:
            stop(process, 124, f"past {seconds:g} s: {' '.join(arguments)[:120]}")
        for pid in tree(process.pid):
            now = usage(pid)
            if not now:
                continue
            retired[(pid, now.proc_start_abstime)] = now.instructions
            if now.phys_footprint > cap:
                stop(process, 137, f"process {pid} held {now.phys_footprint / GB:.2f} GB, "
                                   f"past {cap / GB:g} GB: {name(pid)}")
        if budget is not None and sum(retired.values()) > budget:
            stop(process, 124, f"past {budget:.3g} instructions: {' '.join(arguments)[:120]}")
        time.sleep(0.1)
    code = process.returncode
    sys.exit(code if code >= 0 else 128 - code)


if __name__ == "__main__":
    main()
