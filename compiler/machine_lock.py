#!/usr/bin/env python3
"""The lock of the machine: the long checks run one at a time.

    python3 -I compiler/machine_lock.py COMMAND [ARGUMENT]...

runs the command holding the lock, waiting while another holds it. The
long checks are `compiler/check.sh` and
`scratchpad/kernel-on-machine/measure.py`, each of which takes the lock
itself (`held`), so that two never run at once on one machine, from
any worktree: each is heavy enough that two side by side slow every
session on the machine, and the measure reads its counts badly beside
another.

The lock is `flock` of one file in the cache of the user
(`$XDG_CACHE_HOME/luminus/machine.lock`, by default
`~/.cache/luminus/`), which the system releases when its holder ends,
however it ends. A process run by a holder holds it with it
(`LUMINUS_MACHINE_LOCK` in its environment), so a long check that runs
another does not wait on itself. While it waits, it says who holds it.
"""

import contextlib
import fcntl
import os
import subprocess
import sys
import time

HELD = "LUMINUS_MACHINE_LOCK"
PATH = os.path.join(os.environ.get("XDG_CACHE_HOME") or os.path.expanduser("~/.cache"),
                    "luminus", "machine.lock")


@contextlib.contextmanager
def held(what):
    """Holds the lock while the block runs, `what` named as its holder."""
    if os.environ.get(HELD):
        yield
        return
    os.makedirs(os.path.dirname(PATH), exist_ok=True)
    with open(PATH, "a+") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            lock.seek(0)
            holder = lock.read().strip() or "a process that has not yet said what it is"
            print(f"waiting for the machine, held by {holder}", file=sys.stderr, flush=True)
            fcntl.flock(lock, fcntl.LOCK_EX)
        lock.seek(0)
        lock.truncate()
        lock.write(f"{what} (process {os.getpid()}, since {time.strftime('%H:%M:%S')})\n")
        lock.flush()
        os.environ[HELD] = str(os.getpid())
        try:
            yield
        finally:
            del os.environ[HELD]
            lock.truncate(0)


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    command = sys.argv[1:]
    with held(" ".join(command)):
        code = subprocess.run(command).returncode
    sys.exit(code if code >= 0 else 128 - code)


if __name__ == "__main__":
    main()
