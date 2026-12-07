"""A proposal tested before any code moves (measure 9): which crate each
module or item would be in, and what that would make.

Run, from the root of the repository, once `structure.py` has built the
fact base:

    python3 tools/structure/propose.py <assignment> [--out <file.md>]

The assignment is a text file, one line each, `#` for a comment:

    <crate> <path>

`<path>` is a module, `<package>::<module path>` (`luminus_rules_typing::quote`;
the package alone is its root module), which takes the modules inside it,
or an item, `<package>::<module path>::<name>`, which takes the item
alone. The longest path that matches an item decides; an item no line
matches stays in its crate. `<crate>` is an existing package or a new
name. A field or a variant goes with its type, an item nested in a body
with the body, an item of an impl with the module the impl is in.

It writes, in Markdown, to the file `--out` names or to the output:

- the dependencies between crates the assignment makes (pairs of items,
  items named), and the cycles among them with their cheapest cuts
  (`graphs.cut`: exact up to 16 crates in a cycle);
- the width of each boundary that touches a crate the assignment changes,
  by kind of item;
- what would have to become `pub`: items named from another crate whose
  visibility is narrower, and `pub` items whose module another crate
  cannot reach (they need a `pub` module or a re-export);
- what the language refuses: an inherent impl in another crate than its
  type, and a trait impl in a crate that has neither the trait nor the
  type (the orphan rule, read without its allowance for uncovered type
  parameters and fundamental types, so a refusal here can be accepted by
  the compiler where a local type appears inside the impl's type).

Exact for the names and uses of the fact base (`structure.py`'s
exactness): the source of the libraries and binaries; tests are left out.

Cost: one pass over the items, the names and the uses; the cuts of
`graphs.py` on the graph of crates.
"""

import collections
import os
import sqlite3
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True

import graphs  # noqa: E402
import measures  # noqa: E402

REPOSITORY = os.path.dirname(os.path.dirname(HERE))
COMPILER = os.path.join(REPOSITORY, "compiler")
DATABASE = os.path.join(COMPILER, "target", "structure", "facts.sqlite")


def read_assignment(path):
    lines = []
    with open(path, encoding="utf-8") as handle:
        for number, line in enumerate(handle, start=1):
            text = line.split("#", 1)[0].strip()
            if not text:
                continue
            parts = text.split()
            if len(parts) != 2:
                raise SystemExit(f"{path}:{number}: a line is `<crate> <path>`")
            lines.append((parts[0], parts[1], number))
    return lines


class Assignment:
    def __init__(self, base, lines):
        self.base = base
        self.modules = {}
        self.items = {}
        self.matched = collections.Counter()
        names = {}
        for key, item in base.items.items():
            if self.counted(item) and item[3] != "module":
                names[f"{item[2]}::{item[8]}"] = key
        for crate, path, number in lines:
            if path in names:
                self.items[names[path]] = (crate, number)
            else:
                self.modules[path] = (crate, number)

    def counted(self, item):
        return (not item[9] and self.base.units[item[2]][2] == "lib"
                and item[3] not in ("module", "macro"))

    def module_crate(self, unit, module):
        full = f"{unit}::{module}" if module else unit
        best = None
        for path, (crate, number) in self.modules.items():
            if full == path or full.startswith(path + "::"):
                if best is None or len(path) > len(best[0]):
                    best = (path, crate, number)
        if best is None:
            return self.base.units[unit][1], None
        return best[1], best[2]

    def crate_of(self, key):
        """The crate an owner would be in, and the line that put it there."""
        if key.startswith("mod:"):
            unit, module = key[4:].split("|", 1)
            return self.module_crate(unit, module)
        whole = self.base.owners.owner(key)
        if whole in self.items:
            return self.items[whole]
        item = self.base.items[whole]
        return self.module_crate(item[2], item[5])


def kind_group(base, key):
    return measures.KIND_GROUP.get(base.items[key][3], base.items[key][3])


def analyse(base, lines):
    assignment = Assignment(base, lines)
    used_lines = set()
    crate = {}
    for key, item in base.items.items():
        if assignment.counted(item):
            crate[key], line = assignment.crate_of(key)
            if line is not None:
                used_lines.add(line)
    unmatched = [(name, path, number) for name, path, number in lines if number not in used_lines]

    def owner_crate(owner):
        if owner.startswith("mod:"):
            unit = owner[4:].split("|", 1)[0]
            if base.units[unit][2] != "lib":
                return None
            return assignment.crate_of(owner)[0]
        return crate.get(owner)

    pairs = collections.defaultdict(set)
    named_from = collections.defaultdict(set)
    for view, owner, package, target, kind, how, _, _, _ in base.names:
        if view != "source" or target not in crate:
            continue
        source = owner_crate(owner)
        if source is None or source == crate[target]:
            continue
        pairs[(source, crate[target])].add((owner, target))
        named_from[target].add(source)
    for view, owner, package, target, kind, how in base.uses:
        if view != "source" or target not in crate:
            continue
        source = owner_crate(owner)
        if source is None or source == crate[target]:
            continue
        pairs[(source, crate[target])].add((owner, target))

    original = {key: base.items[key][1] for key in crate}
    changed = {crate[key] for key in crate if crate[key] != original[key]}
    changed |= {original[key] for key in crate if crate[key] != original[key]}

    weights = {edge: len(found) for edge, found in pairs.items()}
    successors = collections.defaultdict(list)
    for source, target in weights:
        successors[source].append(target)
    nodes = sorted({node for edge in weights for node in edge} | set(crate.values()))
    cycles = []
    for component in graphs.components(nodes, successors):
        if len(component) < 2:
            continue
        members = set(component)
        inner = {edge: weight for edge, weight in weights.items()
                 if edge[0] in members and edge[1] in members}
        cycles.append((sorted(component), graphs.cut(sorted(component), inner), inner))

    widths = []
    for (source, target), found in sorted(pairs.items()):
        if source not in changed and target not in changed:
            continue
        targets = {item for _, item in found}
        groups = collections.Counter(kind_group(base, item) for item in targets)
        widths.append((source, target, len(found), len(targets), groups))

    narrower = []
    unreachable = []
    for target, sources in sorted(named_from.items(), key=lambda entry: base.items[entry[0]][8]):
        if crate[target] == original[target] and all(source == original[target] for source in sources):
            continue
        outside = sorted(source for source in sources if source != crate[target])
        if not outside:
            continue
        item = base.items[target]
        if item[3] in ("variant",) or item[3].startswith("trait_") or item[3].startswith("impl_"):
            continue
        if item[6] != "pub":
            narrower.append((target, item[6], outside))
        elif not item[7] and item[3] != "module":
            unreachable.append((target, outside))

    refused = []
    impl_module = {}
    for key, item in base.items.items():
        if item[4].startswith("impl@") and assignment.counted(item):
            impl_module.setdefault(item[4], (item[2], item[5], key))
    def now_and_then(key, package):
        """The crate of an item of an impl's header, now and under the
        assignment; an item outside the workspace stays in its crate."""
        if key in base.items:
            return base.items[key][1], crate.get(key, base.items[key][1])
        return package, package

    for impl, (unit, module, member) in sorted(impl_module.items()):
        _, self_type, self_package, trait, trait_package = base.impls.get(impl, (impl, "-", "-", "-", "-"))
        home_now, home = base.units[unit][1], crate[member]
        type_now, type_then = now_and_then(self_type, self_package)
        trait_now, trait_then = now_and_then(trait, trait_package)
        if (home_now, type_now, trait_now) == (home, type_then, trait_then):
            continue
        type_name = base.display(self_type) if self_type in base.items else self_package
        if trait == "-" and trait_package == "-":
            if type_then != home:
                refused.append((impl, home, f"inherent impl of `{type_name}`, whose type would be in "
                                            f"{type_then}"))
        elif home not in (type_then, trait_then):
            trait_name = base.display(trait) if trait in base.items else trait_package
            refused.append((impl, home, f"impl of `{trait_name}` for `{type_name}`: the trait would be in "
                                        f"{trait_then} and the type in {type_then}"))
    moved_items = sum(1 for key in crate if crate[key] != original[key])
    return {
        "unmatched": unmatched, "moved": moved_items, "changed": sorted(changed), "weights": weights,
        "pairs": pairs, "cycles": cycles, "widths": widths, "narrower": narrower,
        "unreachable": unreachable, "refused": refused,
    }


def report(base, path, result):
    lines = [f"# Proposal `{os.path.basename(path)}`, measured on {base.commit}", ""]
    lines.append(f"{result['moved']} items change crate. Crates touched: "
                 + ", ".join(f"`{name}`" for name in result["changed"]) + ".")
    if result["unmatched"]:
        lines.append("")
        lines.append("Lines that match no item: " + ", ".join(
            f"line {number} (`{path}`)" for _, path, number in result["unmatched"]) + ".")
    lines += ["", "## Dependencies between the crates touched", "",
              "| From | To | Pairs | Items named |", "|---|---|---|---|"]
    for source, target, pair_count, item_count, _ in result["widths"]:
        lines.append(f"| {source} | {target} | {pair_count} | {item_count} |")
    lines += ["", "## Cycles between crates", ""]
    if not result["cycles"]:
        lines.append("None: the crates stay a graph Cargo accepts.")
    for members, cut, inner in result["cycles"]:
        lines.append(f"- {', '.join(members)}: the cheapest cut takes {cut.total} pairs "
                     f"({'exact' if cut.exact else f'heuristic, at least {cut.bound}'}):")
        for source, target, weight in cut.edges:
            examples = sorted(result["pairs"][(source, target)])[:5]
            lines.append(f"  - {source} -> {target}: {weight} pairs, such as "
                         + "; ".join(f"`{base.display(owner)}` -> `{base.display(item)}`"
                                     for owner, item in examples))
    lines += ["", "## The width of each new boundary", "",
              "| From | To | Items | " + " | ".join(measures.GROUPS) + " |",
              "|---|---|---|" + "---|" * len(measures.GROUPS)]
    for source, target, _, item_count, groups in result["widths"]:
        lines.append(f"| {source} | {target} | {item_count} | "
                     + " | ".join(str(groups.get(group, 0)) for group in measures.GROUPS) + " |")
    lines += ["", f"## What would have to become `pub` ({len(result['narrower'])} items)", ""]
    for target, visibility, outside in result["narrower"]:
        lines.append(f"- `{base.display(target)}` ({base.items[target][3]}, now `{visibility}`), named "
                     f"from {', '.join(outside)}")
    lines += ["", f"## `pub` items another crate could not reach ({len(result['unreachable'])})", "",
              "Their module is not `pub` up to the crate root: a `pub` module or a re-export is needed.", ""]
    for target, outside in result["unreachable"]:
        lines.append(f"- `{base.display(target)}` ({base.items[target][3]}), named from {', '.join(outside)}")
    lines += ["", f"## What the language refuses ({len(result['refused'])} impls)", ""]
    for impl, home, why in result["refused"]:
        lines.append(f"- `{impl}` in {home}: {why}")
    return "\n".join(lines) + "\n"


def main():
    arguments = sys.argv[1:]
    if not arguments:
        raise SystemExit("usage: propose.py <assignment> [--out <file.md>]")
    out = None
    if "--out" in arguments:
        index = arguments.index("--out")
        out = arguments[index + 1]
        del arguments[index:index + 2]
    path = arguments[0]
    connection = sqlite3.connect(DATABASE)
    base = measures.Base(connection, COMPILER)
    connection.close()
    text = report(base, path, analyse(base, read_assignment(path)))
    if out:
        with open(out, "w", encoding="utf-8") as handle:
            handle.write(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
