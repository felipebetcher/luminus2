"""Where the time of a run goes, read off the call graph `sample` writes.

Usage: python3 -I profile.py SAMPLE [PREFIX...]

Each frame of the call graph is named by its Rust path (v0 symbols, read
by a small decoder below). A frame's time counts once for each name: a
function inside itself, as a recursion, is counted at its outermost
call. Prints the inclusive share of each crate and of each function of
the compiler, and the self share of each crate. With `ROOT` set to a
function's name, only what is under that function counts.
"""
import os
import re
import sys
from collections import Counter

LINE = re.compile(r"^([ +!:|]*)(\d+) (\S+)")


def identifiers(symbol):
    """The identifiers of the path of a v0 symbol, in order."""
    found = []
    i, n = 0, len(symbol)
    while i < n:
        c = symbol[i]
        start = None
        if c == "C":
            start = i + 1
        elif c == "N" and i + 1 < n and symbol[i + 1].isalpha():
            # The namespace letter, then the inner path; the identifier of
            # this level comes after that path, so only mark a closure.
            i += 2
            continue
        if start is None:
            # An identifier after a path: a disambiguator or a length.
            if c == "s" and i + 1 < n and (symbol[i + 1].isalnum() or symbol[i + 1] == "_"):
                j = symbol.find("_", i)
                if j < 0:
                    break
                i = j + 1
                continue
            if c.isdigit():
                j = i
                while j < n and symbol[j].isdigit():
                    j += 1
                length = int(symbol[i:j])
                if j < n and symbol[j] == "_":
                    j += 1
                found.append(symbol[j:j + length] or "{closure}")
                i = j + length
                continue
            i += 1
            continue
        i = start
        if i < n and symbol[i] == "s":
            j = symbol.find("_", i)
            if j < 0:
                break
            i = j + 1
    return found


def label(symbol):
    if not symbol.startswith("_R"):
        return symbol
    body = symbol[2:]
    stripped = body.lstrip("I")
    depth = 0
    k = 0
    while k + 1 < len(stripped) and stripped[k] == "N" and stripped[k + 1].isalpha():
        depth += 1
        k += 2
    names = identifiers(body)
    return "::".join(names[: depth + 1]) if names else symbol


WAITS = ("__ulock_wait", "semaphore_wait_trap", "__psynch_cvwait", "__psynch_mutexwait", "kevent", "__workq_kernreturn", "mach_msg2_trap")


ROOT = os.environ.get("ROOT")


def main():
    path = sys.argv[1]
    inclusive = Counter()
    crates = Counter()
    selfs = Counter()
    # Each frame open: column, name, crate, count, whether it is the
    # outermost of its name and of its crate, and the samples below it
    # that wait and that its children took.
    stack = []
    total = 0
    waiting = 0

    def close(frame):
        column, name, crate, count, outer_name, outer_crate, waits, children, _ = frame
        busy = count - waits
        if ROOT and not frame[8]:
            if stack:
                stack[-1][6] += waits
                stack[-1][7] += count
            return
        if outer_name:
            inclusive[name] += busy
        if outer_crate:
            crates[crate] += busy
        if name not in WAITS:
            selfs[crate] += count - children
        if stack:
            stack[-1][6] += waits
            stack[-1][7] += count

    with open(path, errors="replace") as lines:
        inside = False
        for line in lines:
            if line.startswith("Call graph:"):
                inside = True
                continue
            if not inside:
                continue
            if not line.strip():
                if stack:
                    break
                continue
            m = LINE.match(line)
            if not m:
                continue
            column = len(m.group(1))
            count = int(m.group(2))
            name = label(m.group(3))
            crate = name.split("::")[0]
            while stack and stack[-1][0] >= column:
                close(stack.pop())
            if not stack:
                total += count
            outer_name = all(s[1] != name for s in stack)
            outer_crate = all(s[2] != crate for s in stack)
            waits = count if name in WAITS else 0
            under = name == ROOT or any(s[1] == ROOT for s in stack)
            stack.append([column, name, crate, count, outer_name, outer_crate, waits, 0, under])
        while stack:
            close(stack.pop())
    busy = sum(selfs.values())
    prefixes = sys.argv[2:] or ["luminus_"]
    print(f"samples {total}, busy {busy}")
    print("crates, inclusive, of the busy samples:")
    for crate, count in crates.most_common():
        if any(crate.startswith(p) for p in prefixes):
            print(f"  {count / busy:6.1%}  {crate}")
    print("crates, self:")
    for crate, count in selfs.most_common(25):
        print(f"  {count / busy:6.1%}  {crate}")
    print("functions, inclusive:")
    for name, count in inclusive.most_common(500):
        if any(name.startswith(p) for p in prefixes):
            print(f"  {count / busy:6.1%}  {name}")


main()
