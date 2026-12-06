# Run from the root: `python3 scratchpad/structure/duplicates.py [--top N] [--json FILE]` (about 10 s); it misses copies under 50 tokens, statements reordered, near-misses outside `fn` bodies, and code a macro writes.
"""Groups of near-copies in compiler/crates/*/src.

One lexer feeds three passes. The lexer drops comments, attributes, `use` and
`mod` declarations, items under `#[cfg(test)]` or `#[test]`, and files named
`tests.rs`. Its normal form maps each identifier to `I` (a macro call to `I!`)
and each literal to `L`; keywords, `self`, lifetimes (as `'`) and punctuation
stay. Two pieces of code have the same shape when their normal forms are equal.

1. Equal functions (Type 2, as CCFinder, Kamiya et al. 2002): each `fn` item
   whose body holds at least MIN_TOKENS tokens, keyed by its normal form.
2. Near-miss functions (Type 3): candidates as NIL (Nakagawa et al. 2021),
   by 5-grams of normal tokens, at least 10 percent of the smaller unit's
   grams shared, a gram held by more than 300 units skipped; then checked as
   NiCad (Roy and Cordy 2008) does, by the longest common subsequence of
   normal tokens over the longer unit, at least SIMILARITY. The subsequence
   is Hyyro's bit-parallel algorithm (2004) on Python integers. A class is
   made as NiCad makes one: the longest unit not yet in a class leads, and
   its class is every unit not yet in a class that is similar to it. No
   chaining: every member is similar to its leader.
3. Fragments (Type 2, as PMD's CPD): each window of WINDOW normal tokens
   with at least VARIETY distinct tokens is hashed (Karp-Rabin). A class of
   equal windows whose predecessors are not one class of the same size starts
   a group, extended while every copy stays equal. Copies that overlap
   another copy of the same group are dropped. A fragment group is dropped
   when each of its copies lies inside a copy of a larger group.

Each group reports, per copy, the share of tokens equal to the first copy
with names and literals kept (`raw`). A high `raw` says the copy was made by
hand from the other; a low one says only the shape agrees.

Lines are counted per copy, first line to last. The totals count each line
of a file once, however many groups hold it.

Cost: the lexer is linear in the source. Pass 3 is linear in tokens, times
the size of the classes. Pass 2 costs, for each pair past the gram filter,
(tokens of one) big-integer operations as wide as the other.
"""
import argparse
import bisect
import collections
import glob
import json
import os
import re

MIN_TOKENS = 50
SIMILARITY = 0.80
GRAM = 5
STOP_GRAM = 300
WINDOW = 80
VARIETY = 20

KEYWORDS = set("""as break const continue crate else enum extern false fn for if impl in let loop
match mod move mut pub ref return self Self static struct super trait true type unsafe use where
while async await dyn box yield""".split())

TOKEN = re.compile(r"""
  (?P<space>\s+)
| (?P<line>//[^\n]*)
| (?P<block>/\*)
| (?P<raw>b?r\#*")
| (?P<string>b?"(?:[^"\\]|\\.)*")
| (?P<char>b?'(?:[^'\\\n]|\\.|\\u\{[0-9a-fA-F]+\})')
| (?P<lifetime>'[A-Za-z_][A-Za-z0-9_]*)
| (?P<number>[0-9][0-9A-Za-z_]*(?:\.[0-9][0-9A-Za-z_]*)?)
| (?P<ident>[A-Za-z_][A-Za-z0-9_]*!?)
| (?P<punct>::|->|=>|==|!=|<=|>=|&&|\|\||\.\.=?|[^\s])
""", re.X | re.S)


def lex(text):
    """Tokens of `text` as (kind, value, line), without comments or blanks."""
    out, i, line, n = [], 0, 1, len(text)
    while i < n:
        m = TOKEN.match(text, i)
        kind, value = m.lastgroup, m.group()
        if kind == "block":
            depth, j = 1, i + 2
            while depth and j < n:
                if text.startswith("/*", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("*/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            value = text[i:j]
        elif kind == "raw":
            hashes = value.count("#")
            value = text[i:text.index('"' + "#" * hashes, m.end()) + 1 + hashes]
            kind = "string"
        if kind not in ("space", "line", "block"):
            out.append((kind, value, line))
        line += value.count("\n")
        i += len(value)
    return out


def item_end(tokens, j):
    """The index after the item starting at `j`: its `;` or its closing `}`."""
    depth = 0
    while j < len(tokens):
        t = tokens[j][1]
        if t in "([{":
            depth += 1
        elif t in ")]}":
            depth -= 1
            if depth == 0 and t == "}":
                return j + 1
        elif t == ";" and depth == 0:
            return j + 1
        elif t == "," and depth < 0:
            return j
        j += 1
    return j


def attribute_end(tokens, i):
    """The index after the attribute `#[..]` or `#![..]` starting at `i`."""
    j = i + (2 if tokens[i + 1][1] == "!" else 1)
    depth = 0
    while True:
        t = tokens[j][1]
        depth += t == "["
        depth -= t == "]"
        j += 1
        if depth == 0:
            return j


def strip(tokens):
    """`tokens` without attributes, test items, `use` and `mod` declarations."""
    out, i = [], 0
    while i < len(tokens):
        value = tokens[i][1]
        if value == "#" and i + 1 < len(tokens) and tokens[i + 1][1] in ("[", "!"):
            j = attribute_end(tokens, i)
            text = "".join(t[1] for t in tokens[i:j])
            i = item_end(tokens, j) if text in ("#[cfg(test)]", "#[test]") else j
            continue
        k = i + 1 if value == "pub" else i
        if value == "pub" and k < len(tokens) and tokens[k][1] == "(":
            while tokens[k][1] != ")":
                k += 1
            k += 1
        if k < len(tokens) and (tokens[k][1] == "use" or (
                tokens[k][1] == "mod" and k + 2 < len(tokens) and tokens[k + 2][1] == ";")):
            i = item_end(tokens, k)
            continue
        out.append(tokens[i])
        i += 1
    return out


def normal(token):
    kind, value, _ = token
    if kind == "ident":
        return value if value in KEYWORDS else ("I!" if value.endswith("!") else "I")
    if kind in ("string", "char", "number"):
        return "L"
    return "'" if kind == "lifetime" else value


class File:
    def __init__(self, path, root):
        self.path = os.path.relpath(path, root)
        self.crate = self.path.split(os.sep)[2]
        with open(path, encoding="utf-8") as f:
            self.tokens = strip(lex(f.read()))
        self.raw = [t[1] for t in self.tokens]
        self.normal = [normal(t) for t in self.tokens]
        self.lines = [t[2] for t in self.tokens]


def functions(file):
    """Each `fn` item with a body, as (index of `fn`, index of its last `}`, name)."""
    out, t = [], file.tokens
    for i in range(len(t) - 1):
        if t[i][1] != "fn" or t[i + 1][0] != "ident":
            continue
        depth, j = 0, i + 2
        while j < len(t):
            v = t[j][1]
            if v in "([" or (v == "<"):
                depth += 1
            elif v in ")]" or (v == ">" and depth > 0):
                depth -= 1
            elif v == ";" and depth == 0:
                break
            elif v == "{" and depth == 0:
                end = item_end(t, j) - 1
                out.append((i, end, t[i + 1][1]))
                break
            j += 1
    return out


def lcs(a, b):
    """Length of the longest common subsequence of a and b (Hyyro 2004)."""
    if len(a) < len(b):
        a, b = b, a
    masks = collections.defaultdict(int)
    for k, x in enumerate(a):
        masks[x] |= 1 << k
    full = (1 << len(a)) - 1
    s = full
    for y in b:
        u = s & masks.get(y, 0)
        s = ((s + u) | (s - u)) & full
    return len(a) - bin(s).count("1")


def similar_functions(units, normal):
    """Pairs (k, other) with other > k whose normal forms are alike."""
    grams, index = [], collections.defaultdict(list)
    for k, s in enumerate(normal):
        g = {hash(s[i:i + GRAM]) for i in range(len(s) - GRAM + 1)}
        grams.append(g)
        for h in g:
            index[h].append(k)
    stop = {h for h, ks in index.items() if len(ks) > STOP_GRAM}
    pairs = {}
    for k, s in enumerate(normal):
        counts = collections.Counter()
        for h in grams[k] - stop:
            for other in index[h]:
                if other > k:
                    counts[other] += 1
        for other, shared in counts.items():
            short, long_ = sorted((len(s), len(normal[other])))
            if short < SIMILARITY * long_ or shared < 0.1 * min(len(grams[k]), len(grams[other])):
                continue
            score = 1.0 if s == normal[other] else lcs(s, normal[other]) / long_
            if score >= SIMILARITY:
                pairs[(k, other)] = score
    return pairs


def function_groups(files):
    units = []
    for fi, f in enumerate(files):
        units.extend((fi, a, b, name) for a, b, name in functions(f) if b - a + 1 >= MIN_TOKENS)
    normal = [tuple(files[fi].normal[a:b + 1]) for fi, a, b, _ in units]
    pairs = similar_functions(units, normal)
    near = collections.defaultdict(dict)
    for (k, o), score in pairs.items():
        near[k][o] = near[o][k] = score
    order = sorted(range(len(units)), key=lambda k: (-len(normal[k]), k))
    placed, groups = set(), []
    for leader in order:
        if leader in placed or not near[leader]:
            continue
        members = [leader] + sorted(o for o in near[leader] if o not in placed)
        if len(members) < 2:
            continue
        placed.update(members)
        copies = []
        for k in members:
            fi, a, b, name = units[k]
            f = files[fi]
            copies.append({"file": f.path, "crate": f.crate, "first": f.lines[a], "last": f.lines[b],
                           "name": name, "fi": fi, "a": a, "b": b,
                           "shape": 1.0 if k == leader else round(near[leader][k], 2)})
        groups.append({"pass": "equal" if len({normal[k] for k in members}) == 1 else "near",
                       "copies": copies})
    return groups, len(units)


def fragment_groups(files):
    stream, where = [], []
    for fi, f in enumerate(files):
        for a in range(len(f.normal)):
            stream.append(f.normal[a])
            where.append((fi, a))
        stream.append(("end", fi))
        where.append((fi, -1))
    ids = {}
    code = [ids.setdefault(x, len(ids)) for x in stream]
    base, mod = 1000003, (1 << 61) - 1
    power = pow(base, WINDOW, mod)
    windows = collections.defaultdict(list)
    seen = collections.Counter()
    h = 0
    blocked = -1  # last index of a file end
    for i, c in enumerate(code):
        if isinstance(stream[i], tuple):
            blocked = i
        h = (h * base + c + 1) % mod
        seen[c] += 1
        if i >= WINDOW:
            out = code[i - WINDOW]
            h = (h - (out + 1) * power) % mod
            seen[out] -= 1
            if seen[out] == 0:
                del seen[out]
        start = i - WINDOW + 1
        if start > blocked and len(seen) >= VARIETY:
            windows[h].append(start)
    klass = {}
    for hh, ps in windows.items():
        if len(ps) > 1:
            for p in ps:
                klass[p] = hh
    groups = []
    for hh, ps in windows.items():
        if len(ps) < 2:
            continue
        before = {klass.get(p - 1) for p in ps}
        if len(before) == 1 and None not in before and len(windows[next(iter(before))]) == len(ps):
            continue
        length = WINDOW
        while True:
            after = {klass.get(p + length - WINDOW + 1) for p in ps}
            if len(after) == 1 and None not in after and len(windows[next(iter(after))]) == len(ps):
                length += 1
            else:
                break
        kept = []
        for p in sorted(ps):
            if not kept or where[p][0] != where[kept[-1]][0] or p >= kept[-1] + length:
                kept.append(p)
        if len(kept) < 2:
            continue
        copies = []
        for p in kept:
            fi, a = where[p]
            b = a + length - 1
            f = files[fi]
            copies.append({"file": f.path, "crate": f.crate, "first": f.lines[a], "last": f.lines[b],
                           "fi": fi, "a": a, "b": b, "shape": 1.0})
        groups.append({"pass": "fragment", "copies": copies})
    return groups


def finish(files, groups):
    """Score, sort and prune the groups, then join those that overlap into families."""
    for g in groups:
        first = g["copies"][0]
        raw0 = files[first["fi"]].raw[first["a"]:first["b"] + 1]
        for c in g["copies"]:
            raw = files[c["fi"]].raw[c["a"]:c["b"] + 1]
            c["raw"] = 1.0 if raw == raw0 else round(lcs(raw0, raw) / max(len(raw0), len(raw)), 2)
            c["tokens"] = c["b"] - c["a"] + 1
        g["lines"] = sum(c["last"] - c["first"] + 1 for c in g["copies"])
        g["crates"] = sorted({c["crate"] for c in g["copies"]})
    groups.sort(key=lambda g: (-g["lines"], g["pass"]))
    kept, spans = [], collections.defaultdict(list)
    for g in groups:
        if g["pass"] == "fragment" and all(
                any(a <= c["a"] and c["b"] <= b for a, b in spans[c["fi"]]) for c in g["copies"]):
            continue
        kept.append(g)
        for c in g["copies"]:
            spans[c["fi"]].append((c["a"], c["b"]))
    parent = list(range(len(kept)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    by_file = collections.defaultdict(list)
    for k, g in enumerate(kept):
        for c in g["copies"]:
            by_file[c["fi"]].append((c["a"], c["b"], k))
    for copies in by_file.values():
        copies.sort()
        reach, owner = -1, None
        for a, b, k in copies:
            if a <= reach:
                parent[find(k)] = find(owner)
            if b > reach:
                reach, owner = b, k
    members = collections.defaultdict(list)
    for k in range(len(kept)):
        members[find(k)].append(k)
    families = []
    for ks in members.values():
        lines = collections.defaultdict(set)
        for k in ks:
            for c in kept[k]["copies"]:
                lines[c["file"]].update(range(c["first"], c["last"] + 1))
        family = [kept[k] for k in sorted(ks, key=lambda k: -kept[k]["lines"])]
        families.append({"lines": sum(len(v) for v in lines.values()),
                         "crates": sorted({c for g in family for c in g["crates"]}),
                         "groups": family})
    for g in kept:
        for c in g["copies"]:
            del c["fi"], c["a"], c["b"]
    families.sort(key=lambda f: -f["lines"])
    return families


VARIANT = re.compile(r"^\s*\|\s*(?:Self|[A-Z]\w*)::[A-Za-z]\w*\b")


def variant_lists(paths):
    """The arms that list three or more variants on lines of their own, by what they answer.

    Most are the other variants of a one-variant view, written out because
    the lints `wildcard_enum_match_arm` and `match_wildcard_for_single_variants`
    refuse `_`. Read from the text, comments and tests included."""
    count, lines, answers = 0, 0, collections.Counter()
    for path in paths:
        run = 0
        with open(path, encoding="utf-8") as f:
            for line in f:
                if not VARIANT.match(line):
                    run = 0
                    continue
                run += 1
                if "=>" in line:
                    if run >= 3:
                        count, lines = count + 1, lines + run
                        answer = line.split("=>", 1)[1].strip()
                        answers[next((a for a in ("None", "false", "true") if answer.startswith(a)),
                                     "an error" if "Err" in answer or "malformed" in answer
                                     else "other")] += 1
                    run = 0
    return count, lines, answers


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", default=".")
    parser.add_argument("--json")
    parser.add_argument("--top", type=int, default=40)
    args = parser.parse_args()
    paths = sorted(p for p in glob.glob(os.path.join(args.root, "compiler/crates/*/src/**/*.rs"),
                                        recursive=True) if os.path.basename(p) != "tests.rs")
    files = [File(p, args.root) for p in paths]
    functions_found, units = function_groups(files)
    families = finish(files, functions_found + fragment_groups(files))
    groups = [g for f in families for g in f["groups"]]

    lines = collections.defaultdict(set)
    for g in groups:
        for c in g["copies"]:
            lines[(c["crate"], c["file"])].update(range(c["first"], c["last"] + 1))
    held = collections.Counter()
    for (crate, _), ls in lines.items():
        held[crate] += len(ls)
    code = collections.Counter()
    for f in files:
        code[f.crate] += len(set(f.lines))
    touching = collections.Counter(c for f in families for c in f["crates"])
    count = collections.Counter(g["pass"] for g in groups)
    print(f"files {len(files)}; lines with code {sum(code.values())}; "
          f"functions of {MIN_TOKENS}+ tokens {units}")
    print(f"classes {len(groups)} (equal functions {count['equal']}, near functions {count['near']}, "
          f"fragments {count['fragment']}); families {len(families)}; "
          f"lines in a copy {sum(held.values())}")
    print(f"families across 2+ crates {sum(1 for f in families if len(f['crates']) > 1)}, "
          f"holding {sum(f['lines'] for f in families if len(f['crates']) > 1)} lines")
    lists, list_lines, answers = variant_lists(paths)
    print(f"arms listing 3+ variants: {lists}, on {list_lines} lines; answering "
          + ", ".join(f"{a} {n}" for a, n in answers.most_common()))
    print(f"{'crate':28} {'code':>6} {'copied':>6} {'share':>6} {'families':>8}")
    for crate in sorted(code, key=lambda c: -held[c]):
        print(f"{crate:28} {code[crate]:6} {held[crate]:6} {held[crate] / max(1, code[crate]):6.1%}"
              f" {touching[crate]:8}")
    for rank, family in enumerate(families[:args.top], 1):
        print(f"\n#{rank} lines {family['lines']} classes {len(family['groups'])} "
              f"crates {','.join(family['crates'])}")
        for g in family["groups"]:
            print(f"  {g['pass']} lines {g['lines']} copies {len(g['copies'])}")
            for c in g["copies"]:
                print(f"     {c['file']}:{c['first']}-{c['last']} {c.get('name', '')} "
                      f"shape {c['shape']} raw {c['raw']}")
    if args.json:
        with open(args.json, "w") as f:
            json.dump(families, f, indent=1)


if __name__ == "__main__":
    main()
