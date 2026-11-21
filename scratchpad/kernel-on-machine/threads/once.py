"""One question asked by several tasks at once: every interleaving, on
small systems, against the machine with no memory.

The protocol searched is the one `../waiting-and-threads.md` proposes:
- a question asked while open on the asker's own frames answers at once
  (Machine.v, `AsksItself`);
- a record of the question that holds where it is asked is taken: what
  the questions open said of each question its run asked must be what
  they say here (`luminus_machine/src/memory.rs`);
- else, where another task runs the question and is stepping (not waiting
  on a fact, not itself waiting on a run), the asker waits for that run;
- else the asker runs the question itself, beside any other run of it;
- a task that stops stepping (it waits on a fact or on a run) lets every
  task waiting on its runs go: each asks again;
- a run that ends leaves its record and lets its waiters go.

Each step of a task is atomic (the memory's lock). What is checked, on
every system:
- every ending of the protocol is the ending of the machine with no memory,
  where every ask runs its rule: each task's results, the facts, and which
  tasks wait on a fact for ever (`ends_alike`, with Memory.v's `replays`
  for what is taken);
- no ending leaves a task waiting on a run (no deadlock);
- the steps have no cycle (no livelock).

`VARIANT=any_owner` waits on a run whose task is not stepping, and
`VARIANT=no_check` takes a record without checking what the questions open
say: each shows the check can fail.

Run: python3 once.py   (a few minutes)
"""

import itertools
import os
import sys

VARIANT = os.environ.get("VARIANT", "")
KEYS = ("A", "B")


def keys_of(stack):
    return [fr[0] for fr in stack if fr[0] is not None]


def note_ask(stack, k):
    """Each run on the stack that `k` is asked outside of notes whether it
    was open below that run."""
    keys = [fr[0] for fr in stack]
    out = []
    for j, fr in enumerate(stack):
        key, prog, pc, results, asked = fr
        if key is not None and k not in keys[j:]:
            below = k in keys[:j]
            asked = asked | {(k, below)}
        out.append((key, prog, pc, results, frozenset(asked)))
    return out


def holds(record, stack):
    answer, asked = record
    if VARIANT == "no_check":
        return True
    keys = keys_of(stack)
    return all((k in keys) == flag for k, flag in asked)


def step_all(st, rules, memo_on):
    tasks, vals, records, inflight = st
    out = []
    for t, (status, stack) in enumerate(tasks):
        if status != "exec":
            continue
        key, prog, pc, results, asked = stack[-1]

        def put(new_status, new_stack, vals_=vals, records_=records, inflight_=inflight, wake=()):
            ts = list(tasks)
            ts[t] = (new_status, tuple(new_stack))
            for w in wake:
                ts[w] = ("exec", ts[w][1])
            return (tuple(ts), vals_, records_, inflight_)

        def released(owner, ts_status):
            # tasks waiting on runs of `owner` go, where it stops stepping
            return [w for w, (s, _) in enumerate(tasks) if isinstance(s, tuple) and s[0] == "wait"
                    and dict(inflight).get(s[1]) == owner and w != owner]

        if pc == len(prog):
            if key is None:
                out.append(put("done", stack))
                continue
            answer = (key, tuple(results))
            rest = list(stack[:-1])
            pk, pp, ppc, pres, pasked = rest[-1]
            rest[-1] = (pk, pp, ppc + 1, pres + (answer,), pasked)
            recs = dict(records)
            if memo_on:
                recs[key] = tuple(sorted(set(recs.get(key, ()) + ((answer, asked),)), key=repr))
            inf = dict(inflight)
            if inf.get(key) == t:
                del inf[key]
            waiters = [w for w, (s, _) in enumerate(tasks) if s == ("wait", key)]
            out.append(put("exec", rest, records_=tuple(sorted(recs.items())), inflight_=tuple(sorted(inf.items())), wake=waiters))
            continue
        op = prog[pc]
        if op[0] == "tell":
            nv = dict(vals)
            nv[op[1]] = max(nv[op[1]], op[2])
            woken = [w for w, (s, _) in enumerate(tasks) if isinstance(s, tuple) and s[0] == "blocked"
                     and nv[s[1]] >= s[2]]
            new = list(stack)
            new[-1] = (key, prog, pc + 1, results, asked)
            out.append(put("exec", new, vals_=tuple(sorted(nv.items())), wake=woken))
            continue
        if op[0] == "read":
            v = dict(vals)[op[1]]
            if v >= op[2]:
                new = list(stack)
                new[-1] = (key, prog, pc + 1, results + ("read",), asked)
                out.append(put("exec", new))
            else:
                out.append(put(("blocked", op[1], op[2]), stack, wake=released(t, None)))
            continue
        # an ask
        k = op[1]
        keys = keys_of(stack)
        if k in keys:
            new = note_ask(stack, k)
            kk, pp, ppc, pres, pasked = new[-1]
            new[-1] = (kk, pp, ppc + 1, pres + ("itself",), pasked)
            out.append(put("exec", new))
            continue
        if memo_on:
            taken = [r for r in dict(records).get(k, ()) if holds(r, stack)]
            if taken:
                answer, rasked = taken[0]
                new = note_ask(stack, k)
                for (k2, _) in rasked:
                    new = note_ask(new, k2)
                kk, pp, ppc, pres, pasked = new[-1]
                new[-1] = (kk, pp, ppc + 1, pres + (answer,), pasked)
                out.append(put("exec", new))
                continue
            owner = dict(inflight).get(k)
            if owner is not None and owner != t and (tasks[owner][0] == "exec" or VARIANT == "any_owner"):
                out.append(put(("wait", k), stack, wake=released(t, None)))
                continue
        inf = dict(inflight)
        if memo_on and k not in inf:
            inf[k] = t
        new = note_ask(stack, k)
        new.append((k, rules[k], 0, (), frozenset()))
        out.append(put("exec", new, inflight_=tuple(sorted(inf.items()))))
    return out


def start(tops):
    tasks = tuple(("exec", ((None, p, 0, (), frozenset()),)) for p in tops)
    return (tasks, (("f", 0),), (), ())


def ending(st):
    tasks, vals, records, inflight = st
    return (tuple((s if s == "done" or (isinstance(s, tuple) and s[0] == "blocked") else s,
                   stack[0][3] if s == "done" else None) for s, stack in tasks), vals)


def explore(rules, tops, memo_on):
    """The endings, and a problem where there is one."""
    s0 = start(tops)
    endings = set()
    # iterative DFS with colours, to find cycles
    colour = {}
    stack = [(s0, iter(step_all(s0, rules, memo_on)))]
    colour[s0] = 1
    nexts0 = step_all(s0, rules, memo_on)
    if not nexts0:
        endings.add(ending(s0))
    while stack:
        st, it = stack[-1]
        nxt = next(it, None)
        if nxt is None:
            colour[st] = 2
            stack.pop()
            continue
        c = colour.get(nxt)
        if c == 1:
            return endings, "livelock"
        if c == 2:
            continue
        colour[nxt] = 1
        succ = step_all(nxt, rules, memo_on)
        if not succ:
            tasks = nxt[0]
            if any(isinstance(s, tuple) and s[0] == "wait" for s, _ in tasks):
                return endings, "deadlock: a task waits on a run for ever"
            endings.add(ending(nxt))
        stack.append((nxt, iter(succ)))
        if len(colour) > 200000:
            return endings, "too big"
    return endings, None


OPS = [("ask", "A"), ("ask", "B"), ("read", "f", 1), ("tell", "f", 1)]
TOP_OPS = [("ask", "A"), ("ask", "B"), ("tell", "f", 1)]


def progs(ops, most, least=0):
    for n in range(least, most + 1):
        for p in itertools.product(ops, repeat=n):
            yield tuple(p)


def main():
    rule_progs = list(progs(OPS, 2))
    tops = list(progs(TOP_OPS, 2, 1))
    checked = 0
    for ra, rb in itertools.product(rule_progs, repeat=2):
        rules = {"A": ra, "B": rb}
        for pair in itertools.combinations_with_replacement(tops, 2):
            reference, problem = explore(rules, pair, False)
            if problem:
                print("reference:", problem, rules, pair)
                return 1
            got, problem = explore(rules, pair, True)
            checked += 1
            if problem:
                print("FAILED", problem, "rules", rules, "tasks", pair)
                return 1
            if len(reference) != 1 or got != reference:
                print("FAILED endings differ", "rules", rules, "tasks", pair)
                print("  no memory:", reference)
                print("  protocol: ", got)
                return 1
    print("checked %d systems, variant %r: nothing failed" % (checked, VARIANT))
    return 0


if __name__ == "__main__":
    sys.exit(main())
