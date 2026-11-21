#!/usr/bin/env python3
"""limit.py SECONDS MEGABYTES COMMAND...: run COMMAND, kill its whole tree
when it passes the time or the summed resident memory."""
import os, signal, subprocess, sys, time
seconds, megabytes = float(sys.argv[1]), int(sys.argv[2])
proc = subprocess.Popen(sys.argv[3:], start_new_session=True)
start = time.time()
def tree_rss():
    out = subprocess.run(["ps", "-A", "-o", "pid=,ppid=,rss="], capture_output=True, text=True).stdout
    children, rss = {}, {}
    for line in out.split("\n"):
        f = line.split()
        if len(f) == 3:
            pid, ppid, r = map(int, f)
            children.setdefault(ppid, []).append(pid); rss[pid] = r
    total, todo = 0, [proc.pid]
    while todo:
        p = todo.pop(); total += rss.get(p, 0); todo += children.get(p, [])
    return total // 1024
peak, reason = 0, None
while proc.poll() is None:
    time.sleep(0.5)
    m = tree_rss(); peak = max(peak, m)
    if m > megabytes: reason = f"memory {m} MB > {megabytes} MB"
    elif time.time() - start > seconds: reason = f"time > {seconds} s"
    if reason:
        os.killpg(proc.pid, signal.SIGKILL); proc.wait(); break
sys.stderr.write(f"[limit] {'KILLED: ' + reason if reason else 'exit ' + str(proc.returncode)}; "
                 f"{time.time() - start:.1f} s, peak {peak} MB\n")
sys.exit(proc.returncode if not reason else 137)
