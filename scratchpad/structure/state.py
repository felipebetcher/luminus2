# Run from the repository root: python3 -I scratchpad/structure/state.py [structs | table STRUCT... | fields STRUCT... | public | dump] > out.txt
"""A text scan of the compiler's structs and of who names each field.

It sees text, not types. A field is matched by its name after a `.`,
inside the scope its visibility allows (the file and its child modules
for a private field, the crate for `pub(crate)`, every crate that
depends on the crate for `pub`). Two structs in one scope with a field
of the same name are both credited with each use; the report marks such
a field "shared name". A write is `.f =`, `.f op=`, `&mut ..f`, a
mutating method of the standard library called on `.f`, or
`mem::replace/take/swap(&mut ..f`. A method of the field's own type
called on it (`.f.log(..)`) is counted apart as a call: the scan cannot
tell whether it takes `&mut self`. Comments, strings and `#[cfg(test)]`
modules are blanked first.
"""

import json
import os
import re
import sys
from collections import defaultdict

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "compiler", "crates")

MUTATING = {
    "push", "pop", "insert", "remove", "clear", "extend", "truncate", "retain",
    "entry", "get_mut", "take", "replace", "drain", "swap_remove", "append",
    "sort", "sort_by", "sort_by_key", "sort_unstable", "dedup", "push_str",
    "iter_mut", "last_mut", "first_mut", "values_mut", "resize", "split_off",
    "set", "get_or_insert", "get_or_insert_with", "as_mut", "swap", "reserve",
    "push_back", "push_front", "pop_back", "pop_front", "shrink_to_fit",
    "mark", "back", "undo", "put", "put_back", "fill", "rotate_left",
}


def blank(text):
    """Comments, strings and chars become spaces; newlines stay."""
    out = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif text.startswith("/*", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/*", j):
                    depth += 1
                    j += 2
                elif text.startswith("*/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            out.append(re.sub(r"[^\n]", " ", text[i:j]))
            i = j
        elif c == "r" and re.match(r'r#*"', text[i:i + 10]) and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
            m = re.match(r'r(#*)"', text[i:])
            close = '"' + m.group(1)
            j = text.find(close, i + len(m.group(0)))
            j = n if j < 0 else j + len(close)
            out.append('""' + re.sub(r"[^\n]", " ", text[i + 2:j]))
            i = j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            j += 1
            out.append('"' + re.sub(r"[^\n]", " ", text[i + 1:j - 1]) + '"')
            i = j
        elif c == "'":
            m = re.match(r"'(\\.[^']*|[^\\'])'", text[i:])
            if m:
                out.append("' '" + " " * (len(m.group(0)) - 3))
                i += len(m.group(0))
            else:
                out.append(c)
                i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def matching(text, open_at):
    depth = 0
    for j in range(open_at, len(text)):
        if text[j] == "{":
            depth += 1
        elif text[j] == "}":
            depth -= 1
            if depth == 0:
                return j
    return len(text) - 1


def drop_tests(text):
    for m in reversed(list(re.finditer(r"#\[cfg\(test\)\]\s*(pub(\([a-z]+\))?\s+)?mod\s+\w+\s*\{", text))):
        end = matching(text, m.end() - 1)
        text = text[:m.start()] + re.sub(r"[^\n]", " ", text[m.start():end + 1]) + text[end + 1:]
    return text


def sources():
    files = {}
    for crate in sorted(os.listdir(ROOT)):
        src = os.path.join(ROOT, crate, "src")
        if not os.path.isdir(src):
            continue
        for dirpath, _, names in os.walk(src):
            for name in names:
                if name.endswith(".rs"):
                    path = os.path.join(dirpath, name)
                    rel = os.path.relpath(path, ROOT)
                    with open(path, encoding="utf-8") as handle:
                        files[rel] = drop_tests(blank(handle.read()))
    return files


def crate_of(rel):
    return rel.split(os.sep)[0]


def module_dir(rel):
    """Files a private item of this file is visible in: it and its children."""
    base = rel[:-3]
    if base.endswith(("/lib", "/main", "/mod")):
        return os.path.dirname(base) + "/"
    return base + "/"


def dependents():
    """Each crate and the crates that depend on it, by the manifests."""
    deps = {}
    for crate in os.listdir(ROOT):
        manifest = os.path.join(ROOT, crate, "Cargo.toml")
        if os.path.exists(manifest):
            with open(manifest, encoding="utf-8") as handle:
                text = handle.read()
            section = re.search(r"\[dependencies\](.*?)(\n\[|$)", text, re.S)
            deps[crate] = set(re.findall(r"^(luminus_\w+)", section.group(1) if section else "", re.M))
    closure = {}

    def below(crate, seen):
        for d in deps.get(crate, ()):
            if d not in seen:
                seen.add(d)
                below(d, seen)
        return seen

    for crate in deps:
        closure[crate] = below(crate, set())
    up = defaultdict(set)
    for crate, under in closure.items():
        up[crate].add(crate)
        for d in under:
            up[d].add(crate)
    return up


def structs(files):
    found = []
    pattern = re.compile(r"(?m)^[ \t]*(pub(?:\([a-z]+\))?\s+)?struct\s+(\w+)(<[^{;]*?>)?\s*(where[^{;]*)?\{")
    for rel, text in files.items():
        for m in pattern.finditer(text):
            end = matching(text, m.end() - 1)
            body = text[m.end():end]
            fields = []
            depth = 0
            start = 0
            parts = []
            for j, ch in enumerate(body):
                if ch in "<([{":
                    depth += 1
                elif ch in ">)]}":
                    depth -= 1
                elif ch == "," and depth == 0:
                    parts.append(body[start:j])
                    start = j + 1
            parts.append(body[start:])
            for part in parts:
                part = re.sub(r"#\[[^\]]*\]", "", part).strip()
                fm = re.match(r"(pub(?:\([a-z]+\))?\s+)?(\w+)\s*:\s*(.*)", part, re.S)
                if fm:
                    fields.append({
                        "name": fm.group(2),
                        "visibility": (fm.group(1) or "").strip() or "private",
                        "type": " ".join(fm.group(3).split()),
                    })
            found.append({
                "name": m.group(2),
                "visibility": (m.group(1) or "").strip() or "private",
                "file": rel,
                "line": text.count("\n", 0, m.start()) + 1,
                "fields": fields,
            })
    return found


def functions(text):
    """The name of the function around each offset, as a sorted list of spans."""
    spans = []
    for m in re.finditer(r"\bfn\s+(\w+)", text):
        brace = text.find("{", m.end())
        semi = text.find(";", m.end())
        if brace < 0 or (0 <= semi < brace):
            continue
        spans.append((brace, matching(text, brace), m.group(1)))
    return spans


def enclosing(spans, at):
    best = None
    for start, end, name in spans:
        if start <= at <= end and (best is None or start > best[0]):
            best = (start, name)
    return best[1] if best else "(item)"


def classify(text, start, end):
    """What the use of a field at text[start:end] does."""
    after = text[end:end + 40]
    if re.match(r"\s*(=[^=>]|[-+*/|&^%]=|<<=|>>=)", after):
        return "set"
    head = text[max(0, start - 200):start]
    line = head[head.rfind("\n") + 1:] if "\n" in head else head
    if re.search(r"&\s*mut\s+[\w.()\[\]*]*$", line) or re.search(r"mem::(replace|take|swap)\(\s*&\s*mut\s+[\w.()\[\]*]*$", line):
        return "lend"
    mm = re.match(r"\s*\.\s*(\w+)\s*(::<[^>]*>)?\s*\(", after)
    if mm:
        return "mutate" if mm.group(1) in MUTATING else "call"
    if re.match(r"\s*\[", after):
        tail = text[end:end + 200]
        close = tail.find("]")
        if close >= 0 and re.match(r"\s*(=[^=>]|[-+*/|&^%]=)", tail[close + 1:]):
            return "set"
    return "read"


def uses(files, scope_files, name):
    pattern = re.compile(r"\.\s*" + re.escape(name) + r"\b(?!\s*(::\s*<[^>]*>\s*)?\()")
    found = []
    for rel in scope_files:
        text = files[rel]
        spans = None
        for m in pattern.finditer(text):
            if text[m.start() - 1:m.start()] == ".":
                continue
            if spans is None:
                spans = functions(text)
            found.append({
                "file": rel,
                "line": text.count("\n", 0, m.start()) + 1,
                "fn": enclosing(spans, m.start()),
                "kind": classify(text, m.start(), m.end()),
            })
    return found


def scope(files, up, struct, field):
    rel = struct["file"]
    vis = field["visibility"]
    if vis == "private" or vis == "pub(self)":
        prefix = module_dir(rel)
        return [f for f in files if f == rel or f.startswith(prefix)]
    if vis in ("pub(crate)", "pub(super)", "pub(in"):
        return [f for f in files if crate_of(f) == crate_of(rel)]
    crates = up.get(crate_of(rel), {crate_of(rel)})
    return [f for f in files if crate_of(f) in crates]


def analyse(files, up, all_structs, struct):
    rows = []
    for field in struct["fields"]:
        within = scope(files, up, struct, field)
        within_set = set(within)
        twins = sum(
            1 for other in all_structs if other is not struct
            and any(f["name"] == field["name"] for f in other["fields"])
            and other["file"] in within_set
        )
        found = uses(files, within, field["name"])
        writes = [u for u in found if u["kind"] in ("set", "lend", "mutate")]
        rows.append({
            "field": field["name"],
            "visibility": field["visibility"],
            "type": field["type"],
            "shared_name": twins,
            "writes": len(writes),
            "write_fns": len({(u["file"], u["fn"]) for u in writes}),
            "write_files": sorted({u["file"] for u in writes}),
            "write_crates": sorted({crate_of(u["file"]) for u in writes}),
            "sets": sum(u["kind"] == "set" for u in found),
            "lends": sum(u["kind"] == "lend" for u in found),
            "mutates": sum(u["kind"] == "mutate" for u in found),
            "calls": sum(u["kind"] == "call" for u in found),
            "calls_files": sorted({u["file"] for u in found if u["kind"] == "call"}),
            "reads": sum(u["kind"] == "read" for u in found),
            "read_files": sorted({u["file"] for u in found if u["kind"] in ("read", "call")}),
            "outside_writes": sorted({u["file"] + ":" + str(u["line"]) for u in writes if u["file"] != struct["file"]}),
        })
    return rows


def main():
    files = sources()
    up = dependents()
    every = structs(files)
    what = sys.argv[1] if len(sys.argv) > 1 else "structs"
    if what == "structs":
        # Each named-field struct with the files that write any of its fields.
        print("struct\tfile\tvis\tfields\tpub_fields\twrite_files\twrite_fns\twrites\tshared")
        for s in every:
            if not s["fields"]:
                continue
            rows = analyse(files, up, every, s)
            wf = {f for r in rows for f in r["write_files"]}
            print("\t".join(map(str, [
                s["name"], s["file"] + ":" + str(s["line"]), s["visibility"], len(s["fields"]),
                sum(f["visibility"] == "pub" for f in s["fields"]), len(wf),
                sum(r["write_fns"] for r in rows), sum(r["writes"] for r in rows),
                sum(1 for r in rows if r["shared_name"]),
            ])))
    elif what == "fields":
        for name in sys.argv[2:]:
            for s in every:
                if s["name"] == name:
                    print(json.dumps({"struct": s["name"], "file": s["file"], "rows": analyse(files, up, every, s)}, indent=1))
    elif what == "public":
        # Public structs with public fields. "naming" is the crates other
        # than its own whose code names the struct; the writes and the
        # literals outside are counted in those crates alone.
        print("struct\tfile\tpub_fields\tfields\tnaming\toutside_write_files\toutside_writes\toutside_makes\tfields_written_outside")
        for s in every:
            if s["visibility"] != "pub":
                continue
            open_fields = [f for f in s["fields"] if f["visibility"] == "pub"]
            if not open_fields:
                continue
            home = crate_of(s["file"])
            def names_it(text, name=s["name"]):
                for m in re.finditer(r"(?<!\w)" + re.escape(name) + r"\b", text):
                    if re.search(r"[A-Z]\w*\s*::\s*$", text[max(0, m.start() - 60):m.start()]):
                        continue
                    if re.match(r"\s*\(", text[m.end():m.end() + 5]) and not re.search(r"struct\s+$", text[max(0, m.start() - 10):m.start()]):
                        continue
                    return True
                return False
            naming = sorted({crate_of(f) for f in files if crate_of(f) != home
                             and crate_of(f) in up.get(home, {home}) and names_it(files[f])})
            outside = [f for f in files if crate_of(f) in naming]
            written, wf, wcount = [], set(), 0
            for field in open_fields:
                ws = [u for u in uses(files, outside, field["name"]) if u["kind"] in ("set", "lend", "mutate")]
                if ws:
                    written.append(field["name"])
                    wf |= {u["file"] for u in ws}
                    wcount += len(ws)
            makes = sum(len(re.findall(r"\b" + re.escape(s["name"]) + r"\s*\{\s*\w+\s*[:,}]", files[f])) for f in outside)
            print("\t".join(map(str, [s["name"], s["file"] + ":" + str(s["line"]), len(open_fields), len(s["fields"]),
                                       ",".join(c.replace("luminus_", "") for c in naming), len(wf), wcount, makes, ",".join(written)])))
    elif what == "table":
        # One line per field of each struct named: FILE:NAME or NAME.
        for wanted in sys.argv[2:]:
            for s in every:
                if wanted not in (s["name"], s["file"] + ":" + s["name"]):
                    continue
                print("## %s  %s:%d  %s" % (s["name"], s["file"], s["line"], s["visibility"]))
                for r in analyse(files, up, every, s):
                    print("  %-22s %-10s twins=%d  writes=%d fns=%d files=%d crates=%d (set %d lend %d mutate %d)  calls=%d in %d files  reads=%d in %d files  | %s" % (
                        r["field"], r["visibility"], r["shared_name"], r["writes"], r["write_fns"],
                        len(r["write_files"]), len(r["write_crates"]), r["sets"], r["lends"], r["mutates"],
                        r["calls"], len(r["calls_files"]), r["reads"], len(r["read_files"]), r["type"][:60]))
    elif what == "dump":
        print(json.dumps(every, indent=1))


if __name__ == "__main__":
    main()
