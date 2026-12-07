# Run from the repository root: python3 -I scratchpad/structure/waits.py [RULE...]
"""List the marks of the rules that name a wait, one row a mark.

A row: the rule and its argument, the file and line of the item the mark
stands above, the item's name, how many times the item names a wait
(`Stop::Waits`, `Refusal::Stuck`, `Escape::Waits`), and the reason as
written. The rules default to `waits`; `keeps_wait`, `forces_wait` and
`drops_error` may be named. The kinds of `designs/waits.md` are read by
hand from these rows and the code; this script only lists and counts.
"""

import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path("compiler/crates")
WAIT = re.compile(r"Stop::Waits|Refusal::Stuck|Escape::Waits")
MARK = re.compile(r"^\s*//(!?)\s*tidy\((\w+)( [^)]*)?\):\s?(.*)$")
ITEM = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:const\s+|unsafe\s+|async\s+)*(fn|enum|struct|impl|type|trait|static|const)\b\s*(?:<[^{]*?>\s*)?([A-Za-z_][\w:<>, ]*)?")


def item_end(lines, start):
    """The last line of the item that begins at `start`, by its braces."""
    depth, opened = 0, False
    for index in range(start, len(lines)):
        code = re.sub(r"//.*", "", lines[index])
        code = re.sub(r'"(?:\\.|[^"\\])*"', '""', code)
        for char in code:
            if char == "{":
                depth, opened = depth + 1, True
            elif char == "}":
                depth -= 1
        if opened and depth <= 0:
            return index
        if not opened and code.rstrip().endswith(";"):
            return index
    return len(lines) - 1


def marks(rules):
    for path in sorted(ROOT.glob("*/src/**/*.rs")):
        lines = path.read_text().splitlines()
        index = 0
        while index < len(lines):
            found = MARK.match(lines[index])
            if not found or found.group(2) not in rules:
                index += 1
                continue
            module, rule, argument, reason = found.groups()
            at = index + 1
            while at < len(lines) and lines[at].lstrip().startswith("//") and not MARK.match(lines[at]):
                reason += " " + lines[at].lstrip()[2:].strip()
                at += 1
            while at < len(lines) and (lines[at].lstrip().startswith("#") or lines[at].lstrip().startswith("//") or not lines[at].strip()):
                at += 1
            head = ITEM.match(lines[at]) if at < len(lines) else None
            name = (head.group(2) or head.group(1)).split("<")[0].split("(")[0].strip() if head else lines[at].strip()[:40]
            end = item_end(lines, at)
            named = sum(len(WAIT.findall(re.sub(r"//.*", "", line))) for line in lines[at : end + 1])
            yield (rule + (argument or ""), f"{path.relative_to(ROOT)}:{at + 1}", name, end - at + 1, named, reason.strip())
            index += 1


def main():
    rules = sys.argv[1:] or ["waits"]
    rows = list(marks(set(rules)))
    for row in rows:
        print("\t".join(str(part) for part in row))
    print(file=sys.stderr)
    for (rule, count) in sorted(Counter(row[0] for row in rows).items()):
        print(f"{count}\t{rule}", file=sys.stderr)
    print(f"{len(rows)}\tmarks; {sum(row[4] for row in rows)} places named in their items", file=sys.stderr)


main()
