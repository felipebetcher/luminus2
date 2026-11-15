#!/usr/bin/env python3
"""Every hash map and set of the compiler is a `luminus_structures::Map` or
`Set`, whose order is the order of its insertions, the same in every run.

The standard `HashMap` and `HashSet` take a hasher seeded anew in each
process: a map iterated where its order reaches an answer gave a block
written differently from one run to the next (a decided hole of
`tests/arithmetic/hypothesis_of_branch.lus` named `many` in one run and
`holds.0` in another), and an order that follows the hash of a key that
holds an address does too. `compiler/clippy.toml` refuses the standard
types.

Run from the root of the repository; safe to run twice. It rewrites every
`.rs` file under `compiler/crates`:

- `HashMap<K, V>` and `HashMap<K, V, WordBuildHasher>` are `Map<K, V>`,
  `HashSet<K>` and `HashSet<K, WordBuildHasher>` are `Set<K>`;
- `::new()` is `::default()`, `::from(...)` is `::from_iter(...)`, and
  `hash_map::Entry` is `luminus_structures::Entry`;
- the imports of `std::collections` lose them and `luminus_structures`
  gives `Map` and `Set` where a file names them.

A map generic over its hasher (`Keyed` of the elaborator's `logs.rs`)
loses the hasher.
"""

import pathlib
import re
import sys

ROOT = pathlib.Path("compiler/crates")
HASHER = re.compile(r"^\s*(luminus_structures::)?WordBuildHasher\s*$")


def split_arguments(text, start):
    """The arguments of the generics opening at text[start] == '<', and
    the index past the closing '>'."""
    depth, nested = 0, 0
    arguments, current = [], ""
    i = start
    while i < len(text):
        c = text[i]
        if c == "<":
            depth += 1
            if depth > 1:
                current += c
        elif c == ">" and text[i - 1] != "-":
            depth -= 1
            if depth == 0:
                arguments.append(current)
                return arguments, i + 1
            current += c
        elif c in "([":
            nested += 1
            current += c
        elif c in ")]":
            nested -= 1
            current += c
        elif c == "," and depth == 1 and nested == 0:
            arguments.append(current)
            current = ""
        else:
            current += c
        i += 1
    return None, start


def rewrite_generics(text, old, new, keep):
    out, i = [], 0
    pattern = re.compile(r"(?<![A-Za-z0-9_])(?:std::collections::)?" + old + r"\s*<")
    while True:
        match = pattern.search(text, i)
        if not match:
            out.append(text[i:])
            return "".join(out)
        open_at = match.end() - 1
        arguments, end = split_arguments(text, open_at)
        if arguments is None:
            out.append(text[i : match.end()])
            i = match.end()
            continue
        if arguments and not arguments[-1].strip():
            arguments = arguments[:-1]
        if len(arguments) == keep + 1 and HASHER.match(arguments[-1]):
            arguments = arguments[:-1]
        if len(arguments) != keep:
            out.append(text[i:end])
            i = end
            continue
        out.append(text[i : match.start()])
        out.append(new + "<" + ",".join(arguments) + ">")
        i = end


def with_capacity(text, old, new):
    pattern = re.compile(r"(?<![A-Za-z0-9_])(?:std::collections::)?" + old + r"::with_capacity\(")
    while True:
        match = pattern.search(text)
        if not match:
            return text
        depth, i = 1, match.end()
        while depth:
            depth += {"(": 1, ")": -1}.get(text[i], 0)
            i += 1
        argument = text[match.end() : i - 1]
        text = (
            text[: match.start()]
            + new
            + "::with_capacity("
            + argument
            + ")"
            + text[i:]
        )


def rewrite(text, current):
    text = rewrite_generics(text, "HashMap", "Map", 2)
    text = rewrite_generics(text, "HashSet", "Set", 1)
    for old, new in (("HashMap", "Map"), ("HashSet", "Set")):
        text = re.sub(
            r"(?<![A-Za-z0-9_])(?:std::collections::)?" + old + r"::new\b",
            new + "::default",
            text,
        )
        text = with_capacity(text, old, new)
        text = re.sub(
            r"(?<![A-Za-z0-9_])(?:std::collections::)?" + old + r"::from\(",
            new + "::from_iter(",
            text,
        )
        text = re.sub(
            r"(?<![A-Za-z0-9_])(?:std::collections::)?" + old + r"::(default|from_iter)\b",
            new + r"::\1",
            text,
        )
        text = re.sub(r"collect::<(?:std::collections::)?" + old + r"\b", "collect::<" + new, text)

    # A map made with the hasher by hand is made with its capacity.
    text = re.sub(
        r"\b(Map|Set)::with_capacity_and_hasher\(([^,()]*(?:\([^()]*\))?[^,()]*), (?:Default::default\(\)|WordBuildHasher::default\(\))\)",
        r"\1::with_capacity(\2)",
        text,
    )
    # Its entries are those of `luminus_structures`.
    text = re.sub(
        r"std::collections::hash_map::Entry\b",
        "crate::Entry" if "luminus_structures/src" in str(current) else "luminus_structures::Entry",
        text,
    )
    # An alias of a map or a set, here or in another file, is made as one.
    for alias in ALIASES | set(re.findall(r"type (\w+)(?:<[^=]*>)? = (?:Map|Set)<", text)):
        text = re.sub(r"(?<![A-Za-z0-9_])" + alias + r"::new\(\)", alias + "::default()", text)
    # A map generic over its hasher has the one hasher now.
    for old, new in (
        (r"Keyed<K, V, S = WordBuildHasher>", "Keyed<K, V>"),
        (r"HashMap<K, V, S>", "Map<K, V>"),
        (r"impl<K, V, S: Default> Default for Keyed<K, V, S>", "impl<K, V> Default for Keyed<K, V>"),
        (r"impl<K: Copy \+ Eq \+ Hash, V, S: BuildHasher> (Log for )?Keyed<K, V, S>", r"impl<K: Copy + Eq + Hash, V> \1Keyed<K, V>"),
        (r"\n    where\n        S: Default,\n    \{", " {"),
        (r"use std::hash::\{BuildHasher, Hash\};", "use std::hash::Hash;"),
    ):
        if "Keyed" in text:
            text = re.sub(old, new, text)

    def imports(match):
        names = [name.strip() for name in match.group(1).split(",") if name.strip()]
        names = [name for name in names if name not in ("HashMap", "HashSet")]
        if not names:
            return ""
        if len(names) == 1:
            return "use std::collections::" + names[0] + ";\n"
        return "use std::collections::{" + ", ".join(names) + "};\n"

    text = re.sub(r"use std::collections::\{([^}]*)\};\n", imports, text)
    text = re.sub(r"use std::collections::(HashMap|HashSet);\n", "", text)
    # The hasher named only where it is imported is no longer used.
    uses_of = [m for m in re.finditer(r"^use [^;]*;\n", text, re.M) if "WordBuildHasher" in m.group(0)]
    inside = sum(m.group(0).count("WordBuildHasher") for m in uses_of)
    if uses_of and text.count("WordBuildHasher") == inside:
        def drop(match):
            line = match.group(0)
            if re.fullmatch(r"use (?:luminus_structures|crate)::WordBuildHasher;\n", line):
                return ""
            line = re.sub(r",\s*WordBuildHasher\b|\bWordBuildHasher\s*,\s*", "", line)
            return re.sub(r"\{(\w+)\}", r"\1", line)
        text = re.sub(r"^use [^;]*WordBuildHasher[^;]*;\n", drop, text, flags=re.M)
    own = "luminus_structures/src" in str(current)
    wanted = [name for name in ("Map", "Set") if re.search(r"(?<![A-Za-z0-9_:])" + name + r"\b[<:]", text)]
    have = re.findall(r"use (?:luminus_structures|crate)::\{?([^;}]*)\}?;", text)
    named = {name.strip() for group in have for name in group.split(",")}
    missing = [name for name in wanted if name not in named]
    if missing:
        line = ("use crate::" if own else "use luminus_structures::") + (
            missing[0] if len(missing) == 1 else "{" + ", ".join(missing) + "}"
        ) + ";\n"
        uses = list(re.finditer(r"^use [^;]*;\n", text, re.M))
        if uses:
            at = uses[-1].end()
        else:
            # After the doc of the module, where a file has no `use`.
            docs = re.match(r"(?://![^\n]*\n)*\n?", text)
            at = docs.end()
            line += "\n"
        text = text[:at] + line + text[at:]
    return text


ALIASES = set()
for current in sorted(ROOT.rglob("*.rs")):
    ALIASES |= set(re.findall(r"type (\w+)(?:<[^=]*>)? = (?:(?:std::collections::)?Hash)?(?:Map|Set)<", current.read_text()))
ALIASES -= {"Map", "Set"}

changed = 0
for current in sorted(ROOT.rglob("*.rs")):
    # Where `Map` and `Set` are made.
    if current.match("luminus_structures/src/map.rs"):
        continue
    before = current.read_text()
    after = rewrite(before, current)
    if after != before:
        current.write_text(after)
        changed += 1
print(f"{changed} files rewritten", file=sys.stderr)
