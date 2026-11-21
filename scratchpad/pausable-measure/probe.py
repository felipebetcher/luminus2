#!/usr/bin/env python3
"""Puts a probe at the start of every function of the checker that takes
the work of a computation (`work: &mut Work<`), numbered from 1, and
writes the numbers to functions.tsv beside this script.

    python3 probe.py            # insert the probes
    python3 probe.py --remove   # take them out
"""
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
SOURCE = os.path.join(HERE, "../../compiler/crates/luminus_checker/src")
LINE = "let _probe = luminus_structures::probe::enter({}, {});"

def files():
    for root, _, names in os.walk(SOURCE):
        for name in sorted(names):
            if name.endswith(".rs"):
                yield os.path.join(root, name)

def matching(text, at, open_, close):
    """The index past the bracket that closes the one at `at`."""
    depth = 0
    i = at
    while i < len(text):
        c = text[i]
        if c == open_ and not (open_ == "<" and False):
            depth += 1
        elif c == close and not (close == ">" and text[i - 1] == "-"):
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    raise ValueError("unbalanced")

def bodies(text):
    """(name, index after the `{` of the body) of each fn taking the work."""
    for match in re.finditer(r"\bfn\s+(\w+)", text):
        line_start = text.rfind("\n", 0, match.start()) + 1
        if text[line_start:match.start()].lstrip().startswith("//"):
            continue
        i = match.end()
        while text[i].isspace():
            i += 1
        if text[i] == "<":
            i = matching(text, i, "<", ">")
        while text[i].isspace():
            i += 1
        if text[i] != "(":
            continue
        close = matching(text, i, "(", ")")
        parameters = text[i:close]
        if not re.search(r"\bwork:\s*&mut\s+Work<", parameters):
            continue
        # The body's brace, or a `;` for a declaration.
        j, depth = close, 0
        while j < len(text):
            c = text[j]
            if c in "([":
                depth += 1
            elif c in ")]":
                depth -= 1
            elif depth == 0 and c == "{":
                yield match.group(1), j + 1, size(parameters[1:-1])
                break
            elif depth == 0 and c == ";":
                break
            j += 1

def split(text):
    """The parameters, split at the commas outside brackets."""
    parts, depth, start = [], 0, 0
    for i, c in enumerate(text):
        if c in "([{<":
            depth += 1
        elif c in ")]}" or (c == ">" and text[i - 1] != "-"):
            depth -= 1
        elif c == "," and depth == 0:
            parts.append(text[start:i]); start = i + 1
    parts.append(text[start:])
    return [p.strip() for p in parts if p.strip()]

def size(parameters):
    """An expression of the bytes of the parameters but the work: what a
    coroutine of the function holds before it first runs."""
    terms = []
    for parameter in split(parameters):
        parameter = re.sub(r"#\[[^\]]*\]\s*", "", parameter)
        if re.fullmatch(r"(mut\s+)?&?(mut\s+)?self", parameter) or parameter in ("self", "&self", "mut self"):
            terms.append("::std::mem::size_of_val(&self)")
            continue
        pattern, _, type_ = parameter.partition(":")
        pattern, type_ = pattern.strip(), type_.strip()
        if pattern == "work":
            continue
        name = re.fullmatch(r"(?:mut\s+)?(\w+)", pattern)
        if name:
            terms.append(f"::std::mem::size_of_val(&{name.group(1)})")
        else:
            terms.append(f"::std::mem::size_of::<{type_}>()")
    return " + ".join(terms) or "0"

def insert():
    rows = []
    number = 0
    for path in files():
        text = open(path).read()
        found = list(bodies(text))
        out, last = [], 0
        for name, at, bytes in found:
            number += 1
            line = text.count("\n", 0, at) + 1
            rows.append((number, os.path.relpath(path, SOURCE), line, name))
            out.append(text[last:at])
            out.append("\n" + LINE.format(number, bytes))
            last = at
        out.append(text[last:])
        if found:
            open(path, "w").write("".join(out))
    with open(os.path.join(HERE, "functions.tsv"), "w") as table:
        for row in rows:
            table.write("\t".join(map(str, row)) + "\n")
    print(number, "functions probed")

def remove():
    pattern = re.compile(r"\n\s*let _probe = luminus_structures::probe::enter\(.*?\);(?=\n)", re.S)
    for path in files():
        text = open(path).read()
        new = pattern.sub("", text)
        if new != text:
            open(path, "w").write(new)

if __name__ == "__main__":
    remove() if "--remove" in sys.argv else insert()
