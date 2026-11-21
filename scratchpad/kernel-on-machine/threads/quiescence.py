"""Every interleaving of the threads of one machine, on small programs.

The protocol searched is the one `../waiting-and-threads.md` proposes for task steps
on several threads beside space steps:
- a fact has a lock; a tell joins under it and wakes, under it, every
  task whose threshold it now meets, counting each woken task active
  before it lets go;
- a read takes no lock where the value already meets its threshold;
  otherwise it takes the lock, reads again, and registers as a waiter;
- each space counts its active tasks: a running task in every space from
  its own out, a task blocked on a fact in the spaces strictly inside the
  space that made the fact (`choosing.rs`, `recount`);
- one thread at a time takes a step of a space (the settle lock), and only
  of a space whose count is 0, the innermost first;
- a conflict marks its attempt failed at once and resumes the attempt's
  waiter; a task inside a failed attempt goes on to its next step's start,
  then leaves, uncounting itself.

Each count change is its own atomic step, so a thread may stop between
any two of them. What is checked:
- `false settle`: wherever a space steps, Machine.v's `settled` holds of
  it: no task inside can step, none is mid-step, and every task blocked
  inside waits on a fact made inside it with its threshold unmet;
- `lost wake`: where nothing can move, no task waits on a fact whose
  value meets its threshold;
- `count`: where nothing can move, the count of each space that has not
  ended is what a scan finds;
- `stuck`: no state where nothing can move holds a task that can step.

Two variants break the protocol, to show the checks can fail:
`VARIANT=unlocked_read` registers a reader without the fact's lock, and
`VARIANT=end_first` lets a teller whose tell is its last step uncount
itself before it counts the task it woke. Two variants that move a count
change past the unlock (`late`, `wake_late`) pass: a teller stands inside
the space that made the fact (Machine.v, C1), so it is counted wherever
the task it wakes is to be counted, until its step ends.

Run: python3 quiescence.py   (about a minute)
"""

import itertools
import os
import sys

VARIANT = os.environ.get("VARIANT", "")

# Spaces: 0 the frame S, 1 an attempt I inside S. Facts: 'a' made in S,
# 'b' made in I. A task in I has I and S around it.
UP = {0: None, 1: 0}
MAKER = {"a": 0, "b": 1}


def chain(space):
    out = []
    while space is not None:
        out.append(space)
        space = UP[space]
    return out


def active_set(task_space, state, fact):
    """The spaces a task counts in: every space around it where it runs;
    those strictly inside the fact's maker where it waits."""
    spaces = chain(task_space)
    if state == "run":
        return tuple(spaces)
    maker = MAKER[fact]
    return tuple(spaces[: spaces.index(maker)]) if maker in spaces else tuple(spaces)


# A task: (space, program, pc, status, wait, counted)
# status: 'ready' | 'run' | 'blocked' | 'done' | 'waitspace'
# program ops: ('tell', f, v) ('read', f, v) ('fail',)
# A thread: None (idle) or (task index, phase, pending): pending is a list
# of count changes still to do, each (space, +1/-1), then what follows.


def initial(programs_s, programs_i):
    tasks = []
    # the waiter of I, in S: waits for I to end, then runs its rest
    tasks.append([0, programs_s[0], 0, "waitspace", None, ()])
    for p in programs_s[1:]:
        tasks.append([0, p, 0, "ready", None, active_set(0, "run", None)])
    for p in programs_i:
        tasks.append([1, p, 0, "ready", None, active_set(1, "run", None)])
    counts = [0, 0]
    for t in tasks:
        for s in t[5]:
            counts[s] += 1
    return dict(
        tasks=[tuple(t) for t in tasks],
        vals={"a": 0, "b": 0},
        lock={"a": None, "b": None},
        waiters={"a": (), "b": ()},
        counts=tuple(counts),
        failed=False,
        ended={0: False, 1: False},
        threads=(None, None),
        settler=None,
        log=(),
    )


def freeze(st):
    return (
        tuple(st["tasks"]),
        tuple(sorted(st["vals"].items())),
        tuple(sorted(st["lock"].items())),
        tuple(sorted(st["waiters"].items())),
        st["counts"],
        st["failed"],
        tuple(sorted(st["ended"].items())),
        st["threads"],
        st["settler"],
    )


def copy(st):
    return dict(
        tasks=list(st["tasks"]),
        vals=dict(st["vals"]),
        lock=dict(st["lock"]),
        waiters=dict(st["waiters"]),
        counts=list(st["counts"]),
        failed=st["failed"],
        ended=dict(st["ended"]),
        threads=list(st["threads"]),
        settler=st["settler"],
        log=st["log"],
    )


def done(st):
    st["counts"] = tuple(st["counts"])
    st["threads"] = tuple(st["threads"])
    return st


def dead(st, t):
    return st["tasks"][t][0] == 1 and st["failed"]


def recount_change(old, new):
    """The count changes from `old` to `new`: increments first."""
    inc = [(s, 1) for s in new if s not in old]
    dec = [(s, -1) for s in old if s not in new]
    return inc, dec


def moves(st):
    """Every state one atomic step away, with a label."""
    out = []
    tasks = st["tasks"]
    for k, th in enumerate(st["threads"]):
        if th is None:
            # take a ready task
            for t, task in enumerate(tasks):
                if task[3] == "ready" and not any(
                    x is not None and x[0] == t for x in st["threads"]
                ):
                    n = copy(st)
                    n["threads"][k] = (t, "start", ())
                    sp, prog, pc, _, w, c = task
                    n["tasks"][t] = (sp, prog, pc, "run", w, c)
                    out.append(("take", done(n)))
            continue
        t, phase, pending = th
        sp, prog, pc, status, wait, counted = tasks[t]
        if pending:
            # one count change at a time; a pending item may also be
            # ('unlock', f) or ('wake', task) or ('idle',)
            item, rest = pending[0], pending[1:]
            n = copy(st)
            if item[0] == "unlock":
                n["lock"][item[1]] = None
            elif item[0] == "push":
                w = item[1]
                ws, wp, wpc, wstat, ww, wc = n["tasks"][w]
                n["tasks"][w] = (ws, wp, wpc, "ready", None, wc)
            elif item[0] == "idle":
                n["threads"][k] = None
                out.append(("count", done(n)))
                continue
            elif item[0] == "end":
                n["tasks"][t] = (sp, prog, pc, "done", None, ())
            else:
                s, d = item
                n["counts"][s] += d
            n["threads"][k] = (t, phase, rest) if rest else (t, "start", ())
            out.append(("count", done(n)))
            continue
        # phase 'start': the next step of the task
        if dead(st, t):
            n = copy(st)
            n["tasks"][t] = (sp, prog, pc, "done", None, ())
            n["threads"][k] = (t, "leave", tuple((s, -1) for s in counted) + (("idle",),))
            out.append(("dies", done(n)))
            continue
        if pc == len(prog):
            n = copy(st)
            n["threads"][k] = (t, "leave", (("end",),) + tuple((s, -1) for s in counted) + (("idle",),))
            out.append(("ends", done(n)))
            continue
        op = prog[pc]
        if op[0] == "read":
            f, v = op[1], op[2]
            if phase == "start":
                n = copy(st)
                if st["vals"][f] >= v:
                    n["tasks"][t] = (sp, prog, pc + 1, "run", None, counted)
                    out.append(("read fast", done(n)))
                else:
                    n["threads"][k] = (t, "lock", ())
                    out.append(("read slow", done(n)))
                continue
            if phase == "lock":
                if VARIANT == "unlocked_read" or st["lock"][f] is None:
                    n = copy(st)
                    if VARIANT != "unlocked_read":
                        n["lock"][f] = k
                    if VARIANT == "unlocked_read" and phase == "lock":
                        # the value read before, not again
                        n["threads"][k] = (t, "register", ())
                        out.append(("read unlocked", done(n)))
                        continue
                    if st["vals"][f] >= v:
                        n["tasks"][t] = (sp, prog, pc + 1, "run", None, counted)
                        n["threads"][k] = (t, "start", (("unlock", f),))
                    else:
                        new = active_set(sp, "blocked", f)
                        inc, dec = recount_change(counted, new)
                        n["tasks"][t] = (sp, prog, pc, "blocked", (f, v), new)
                        n["waiters"][f] = n["waiters"][f] + (t,)
                        if VARIANT == "late":
                            steps = (("unlock", f),) + tuple(inc) + tuple(dec) + (("idle",),)
                        else:
                            steps = tuple(inc) + tuple(dec) + (("unlock", f), ("idle",))
                        n["threads"][k] = (t, "block", steps)
                    out.append(("read locked", done(n)))
                continue
            if phase == "register":
                n = copy(st)
                new = active_set(sp, "blocked", f)
                inc, dec = recount_change(counted, new)
                n["tasks"][t] = (sp, prog, pc, "blocked", (f, v), new)
                n["waiters"][f] = n["waiters"][f] + (t,)
                n["threads"][k] = (t, "block", tuple(inc) + tuple(dec) + (("idle",),))
                out.append(("register", done(n)))
                continue
        if op[0] == "tell":
            f, v = op[1], op[2]
            if st["lock"][f] is None:
                n = copy(st)
                n["lock"][f] = k
                n["vals"][f] = max(n["vals"][f], v)
                woken = [w for w in st["waiters"][f] if n["vals"][f] >= n["tasks"][w][4][1]]
                n["waiters"][f] = tuple(w for w in st["waiters"][f] if w not in woken)
                steps = []
                for w in woken:
                    ws, wp, wpc, _, ww, wc = n["tasks"][w]
                    new = active_set(ws, "run", None)
                    inc, dec = recount_change(wc, new)
                    # the woken task is counted as it will be; it goes on
                    # the queue once its counts are in
                    n["tasks"][w] = (ws, wp, wpc + 1, "woken", None, new)
                    if VARIANT == "wake_late":
                        steps += [("unlock", f)] + inc + dec + [("push", w)]
                    else:
                        steps += inc + dec + [("push", w)]
                if VARIANT != "wake_late" or not woken:
                    steps.append(("unlock", f))
                if VARIANT == "end_first" and pc + 1 == len(prog):
                    n["tasks"][t] = (sp, prog, pc + 1, "done", None, ())
                    steps = [(x, -1) for x in counted] + steps + [("idle",)]
                    n["threads"][k] = (t, "leave", tuple(steps))
                    out.append(("tell", done(n)))
                    continue
                n["tasks"][t] = (sp, prog, pc + 1, "run", None, counted)
                n["threads"][k] = (t, "tell", tuple(steps))
                out.append(("tell", done(n)))
            continue
        if op[0] == "fail":
            n = copy(st)
            n["tasks"][t] = (sp, prog, pc + 1, "run", None, counted)
            steps = []
            if not st["failed"] and sp == 1:
                n["failed"] = True
                n["ended"][1] = True
                n["log"] = st["log"] + ("I failed",)
                # the waiter of I goes on, counted first
                ws, wp, wpc, _, ww, wc = n["tasks"][0]
                new = active_set(ws, "run", None)
                inc, dec = recount_change(wc, new)
                n["tasks"][0] = (ws, wp, wpc, "woken", None, new)
                steps = inc + dec + [("push", 0)]
            n["threads"][k] = (t, "fail", tuple(steps)) if steps else (t, "start", ())
            out.append(("conflict", done(n)))
            continue
    # the settler: one space step at a time, innermost first
    if st["settler"] is None:
        for s in (1, 0):
            if st["ended"][s] or st["counts"][s] != 0:
                continue
            n = copy(st)
            problem = not_settled(st, s)
            if problem:
                n["log"] = st["log"] + ("FALSE SETTLE of %d: %s" % (s, problem),)
            # S settled with I not ended refuses I, the stuck group inside
            # it (Machine.v, `stuck_inside`); else the space ends
            target = 1 if not st["ended"][1] else s
            n["ended"][target] = True
            steps = []
            if target == 1:
                # refused as stuck: its tasks dropped, its waiter resumed
                for t, task in enumerate(n["tasks"]):
                    if task[0] == 1 and task[3] == "blocked":
                        f = task[4][0]
                        n["waiters"][f] = tuple(w for w in n["waiters"][f] if w != t)
                        n["tasks"][t] = (task[0], task[1], task[2], "done", None, ())
                ws, wp, wpc, _, ww, wc = n["tasks"][0]
                if n["tasks"][0][3] == "waitspace":
                    new = active_set(ws, "run", None)
                    inc, dec = recount_change(wc, new)
                    n["tasks"][0] = (ws, wp, wpc, "woken", None, new)
                    steps = inc + dec + [("push", 0)]
            n["settler"] = tuple(steps) if steps else None
            out.append(("settle %d" % s, done(n)))
            break
    else:
        pending = st["settler"]
        item, rest = pending[0], pending[1:]
        n = copy(st)
        if item[0] == "push":
            ws, wp, wpc, wstat, ww, wc = n["tasks"][item[1]]
            n["tasks"][item[1]] = (ws, wp, wpc, "ready", None, wc)
        else:
            n["counts"][item[0]] += item[1]
        n["settler"] = rest if rest else None
        out.append(("settler count", done(n)))
    return out


def inside(space, s):
    return s in chain(space)


def not_settled(st, s):
    """Machine.v's `settled`, by a scan; the reason where it fails."""
    for t, (sp, prog, pc, status, wait, counted) in enumerate(st["tasks"]):
        if not inside(sp, s) or status == "done":
            continue
        if sp == 1 and st["failed"]:
            # dropped with its attempt; a thread may still be letting go
            # of a lock it took for it, which no step inside reads
            if any(x is not None and x[0] == t and any(i[0] in (0, 1) for i in x[2])
                   for x in st["threads"]):
                return "task %d of a failed attempt has counts still to change" % t
            continue
        if status in ("ready", "run", "woken"):
            return "task %d can step (%s)" % (t, status)
        if status == "waitspace":
            if st["ended"][1]:
                return "task %d's attempt ended" % t
            continue
        f, v = wait
        if st["vals"][f] >= v:
            return "task %d waits on %s >= %d, which holds" % (t, f, v)
        if not inside(MAKER[f], s):
            return "task %d waits on %s, made outside" % (t, f)
    return None


def scan_counts(st):
    counts = [0, 0]
    for (sp, prog, pc, status, wait, counted) in st["tasks"]:
        if status == "done":
            continue
        for s in counted:
            counts[s] += 1
    return counts


def explore(programs_s, programs_i):
    start = done(initial(programs_s, programs_i))
    seen = set()
    stack = [start]
    finals = 0
    while stack:
        st = stack.pop()
        key = freeze(st)
        if key in seen:
            continue
        seen.add(key)
        for entry in st["log"]:
            if entry.startswith("FALSE"):
                return "false settle: " + entry, len(seen)
        nxt = moves(st)
        if not nxt:
            finals += 1
            for t, (sp, prog, pc, status, wait, counted) in enumerate(st["tasks"]):
                if status == "blocked" and not (sp == 1 and st["failed"]) and not st["ended"][sp]:
                    f, v = wait
                    if st["vals"][f] >= v:
                        return "lost wake: task %d on %s" % (t, f), len(seen)
                if status in ("ready", "woken"):
                    return "stuck: task %d can step" % t, len(seen)
            live = [0, 0]
            for (sp, prog, pc, status, wait, counted) in st["tasks"]:
                if status != "done" and not (sp == 1 and st["failed"]):
                    for s in counted:
                        live[s] += 1
            scanned = scan_counts(st)
            if any(st["counts"][x] != scanned[x] for x in (0, 1) if not st["ended"][x]):
                return "count: %s against %s" % (st["counts"], scan_counts(st)), len(seen)
            continue
        for _, n in nxt:
            stack.append(n)
    return None, len(seen)


OPS_S = [("tell", "a", 1), ("read", "a", 1), ("tell", "a", 2), ("read", "a", 2)]
OPS_I = [("tell", "b", 1), ("read", "b", 1), ("read", "a", 1), ("fail",), ("tell", "b", 2), ("read", "b", 2)]


def programs(ops, most):
    for n in range(0, most + 1):
        for p in itertools.product(ops, repeat=n):
            yield tuple(p)


def main():
    checked = states = 0
    shapes = [(2, 1, 2), (1, 2, 2), (2, 2, 1)]  # tasks in S (the waiter first), tasks in I, ops each
    for in_s, in_i, most in shapes:
        ps = list(programs(OPS_S, most))
        pi = list(programs(OPS_I, most))
        for prog_s in itertools.product(ps, repeat=in_s):
            for prog_i in itertools.combinations_with_replacement(pi, in_i):
                problem, n = explore(list(prog_s), list(prog_i))
                checked += 1
                states += n
                if problem:
                    print("FAILED", problem, "S:", prog_s, "I:", prog_i)
                    return 1
    print("checked %d systems, %d states, variant %r: nothing failed" % (checked, states, VARIANT))
    return 0


if __name__ == "__main__":
    sys.exit(main())
