#!/usr/bin/env python3
"""Runs a command, and kills it where one of its processes holds too much.

    python3 -I compiler/capped.py [--cap GB] [--seconds N] COMMAND [ARGUMENT]...

Every test or program run on this machine goes through this, so that no
run can take the machine's memory: each process the command starts,
however deep, is read every tenth of a second, and where one holds more
than the cap (4 GB unless given) the whole command is killed, which is
said on standard error, and the exit is 137. A run that reaches the cap
is a defect of the implementation, to be found in the code, never a run
to repeat with a larger cap.

With `--seconds`, the whole command is killed past that many seconds,
said on standard error, and the exit is 124. The seconds are chosen for
the run, from what it takes: a run of ten seconds that goes on for an
hour is a run gone wrong, found at once. A limit kept by a wrapper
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


def children(pid):
    """The processes whose parent is `pid`, asked of the kernel."""
    listed = (ctypes.c_int * 4096)()
    count = LIBPROC.proc_listchildpids(pid, listed, ctypes.sizeof(listed))
    return [child for child in listed[:max(count, 0)] if child > 0]


def tree(root):
    """`root` and every process under it. Each process is asked for its
    children in place, so a read costs the processes of the tree, where
    listing every process of the machine (`ps -A`) ten times a second
    took a sixth of a core."""
    found, left = [], [root]
    while left:
        pid = left.pop()
        found.append(pid)
        left.extend(children(pid))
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
    while arguments[:1] in (["--cap"], ["--seconds"]):
        if arguments[0] == "--cap":
            cap = int(float(arguments[1]) * GB)
        else:
            seconds = float(arguments[1])
        arguments = arguments[2:]
    if not arguments:
        sys.exit(__doc__)
    started = time.monotonic()
    process = subprocess.Popen(arguments)
    while process.poll() is None:
        if seconds is not None and time.monotonic() - started > seconds:
            stop(process, 124, f"past {seconds:g} s: {' '.join(arguments)[:120]}")
        for pid in tree(process.pid):
            now = usage(pid)
            if now and now.phys_footprint > cap:
                stop(process, 137, f"process {pid} held {now.phys_footprint / GB:.2f} GB, "
                                   f"past {cap / GB:g} GB: {name(pid)}")
        time.sleep(0.1)
    code = process.returncode
    sys.exit(code if code >= 0 else 128 - code)


if __name__ == "__main__":
    main()
