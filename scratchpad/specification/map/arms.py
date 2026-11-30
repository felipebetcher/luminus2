#!/usr/bin/env python3
"""Lists the tables of the compiler that end in a silent catch-all arm.

A `match` with three or more written arms and an arm `_ =>` that answers
none, false or nothing is a table with a default: a case nobody wrote is
answered by the default, and the compiler says nothing. A `match` of one
or two arms and `_` is a reading of one shape, which is what it says.

Writes arms.json: for each such `match`, its module, its line, the
function it is in, what is matched, how many arms are written, the
patterns of those arms, and what the catch-all answers.
Read by the indentation `cargo fmt` gives: the arms of a `match` stand
one level inside its line.
Run from the root of the repository.
Time: O(the bytes of the sources).
"""

import json
import os
import re

ROOT = os.getcwd()
CRATES = os.path.join(ROOT, "compiler", "crates")
OUT = os.path.join(ROOT, "scratchpad", "specification", "map", "arms.json")

SILENT = re.compile(r"^(return )?(Ok\()?(None|false|\(\))\)?[,;]?$|^\{\},?$|^(continue|return|break),?$")
ARM = re.compile(r"^(\s*)(.+?) =>(.*)$")


def tables(path):
    lines = open(path, encoding="utf-8", errors="replace").read().split("\n")
    function = ""
    for index, line in enumerate(lines):
        named = re.match(r"\s*(?:pub(?:\([a-z]+\))? )?(?:const )?fn ([a-z_0-9]+)", line)
        if named:
            function = named.group(1)
        arm = re.match(r"^(\s*)_ => (.*)$", line)
        if not arm:
            continue
        indent, body = arm.group(1), arm.group(2).strip()
        if not SILENT.match(body):
            continue
        # Walk up to the `match` line: the first line less indented.
        patterns = []
        head = None
        for back in range(index - 1, max(-1, index - 400), -1):
            above = lines[back]
            if not above.strip():
                continue
            depth = len(above) - len(above.lstrip())
            if depth < len(indent):
                head = (back, above.strip())
                break
            if depth == len(indent):
                written = ARM.match(above)
                if written and not above.strip().startswith("//"):
                    patterns.append(written.group(2).strip())
        if head is None or "match" not in head[1]:
            continue
        matched = re.search(r"match (.*?)\s*\{?$", head[1])
        yield {
            "line": index + 1,
            "function": function,
            "matched": matched.group(1) if matched else head[1],
            "arms_written": len(patterns),
            "patterns": list(reversed(patterns))[:40],
            "catch_all_answers": body.rstrip(","),
        }


def main():
    out = []
    for crate in sorted(os.listdir(CRATES)):
        for directory, _, files in os.walk(os.path.join(CRATES, crate, "src")):
            for file in sorted(files):
                if not file.endswith(".rs"):
                    continue
                path = os.path.join(directory, file)
                module = os.path.relpath(path, CRATES).replace("/src/", "/", 1)
                for table in tables(path):
                    if table["arms_written"] >= 3:
                        table["module"] = module
                        out.append(table)
    with open(OUT, "w", encoding="utf-8") as file:
        json.dump(out, file, indent=1)
        file.write("\n")
    by_crate = {}
    for table in out:
        crate = table["module"].split("/")[0]
        by_crate[crate] = by_crate.get(crate, 0) + 1
    print(len(out), "tables with a silent catch-all;", ", ".join(f"{c.replace('luminus_', '')} {n}" for c, n in sorted(by_crate.items(), key=lambda item: -item[1])))


if __name__ == "__main__":
    main()
