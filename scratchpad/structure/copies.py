"""The candidates for `copies.md`: places that may hold one piece of
knowledge twice, found in the fact base of the structure tool.

Run from the root of the repository, after `python3
tools/structure/structure.py` has built
`compiler/target/structure/facts.sqlite`:

    python3 scratchpad/structure/copies.py

It prints three lists of candidates and two counts. A candidate is not a
copy: each was read by hand, and `copies.md` says which are. It changes
nothing.

1. Bodies that call the same functions of the rules. A function of the
   checker whose calls into the rules' layers are, weighted by how rare
   each callee is, close to those of a function of the rules, or of
   another function of the checker in another file. A pair where one
   calls the other is left out: that is a reader asking, not a copy.
2. One name, two functions. A function or inherent method of the
   checker whose name a function of the rules, or of another crate of the
   checker, also defines, where the two share two callees of the rules
   or the name asks a question (`is_`, `has_`, `holds_`, `may_`, `can_`).
3. Fields that mirror. A struct of the checker whose field names are
   mostly those of a struct of another crate.
4. The readers of spent and live: every function outside
   `path_index.rs` that names one of its functions, `live_held`,
   `live_tokens` or `spent_whole`.
5. The ways up to a top: the functions of the checker's crates that the
   three tops reach (the callers of `blame_ended`), and those a top
   reaches by a path with no keeper of a wait on it. A keeper is a
   function that names `steps::postpone`, `waiting::keep`, `find_among`,
   `stages::pressed` or `checker::failing`. This is an upper bound: the
   facts do not say which function can give a wait.

Cost: the pairs of bodies are compared through an index from each named
item to the bodies that name it, so the work is the sum over items of
the square of their namers, cut at a hundred namers per item.
"""

import collections
import math
import sqlite3

DATABASE = "compiler/target/structure/facts.sqlite"
PROPOSE = {
    "luminus_checker_state", "luminus_checker_report", "luminus_checker_unification",
    "luminus_checker_search", "luminus_checker_tokens", "luminus_checker",
    "luminus_decision_procedures",
}
DECIDE = {
    "luminus_rules_block_in_work", "luminus_rules_conversion", "luminus_rules_use_count", "luminus_rules_typing",
    "luminus_rules_writer", "luminus_rules", "luminus_values",
}
BODIES = ("function", "method", "impl_method", "trait_method")
# An item named by more bodies than this says nothing of what two share.
COMMON = 100
# What a pair of bodies must share to be shown.
SHARED = 4
SIMILAR = 0.35


def connect():
    return sqlite3.connect(f"file:{DATABASE}?mode=ro", uri=True)


def load(database):
    items = {}
    for key, package, kind, path, parent in database.execute(
        "SELECT key, package, kind, path, parent FROM items WHERE test_only = 0"
    ):
        items[key] = (package, kind, path or "", parent)
    named = collections.defaultdict(set)
    for owner, target in database.execute(
        "SELECT owner, target FROM names WHERE view = 'source'"
    ):
        if owner in items and target in items and items[target][0] in DECIDE:
            if items[target][1] in BODIES or items[target][1] == "constant":
                named[owner].add(target)
    return items, named


def short(key):
    return key.removeprefix("crates/").replace("/src/", "/")


def name_of(items, key):
    return items[key][2].split("::")[-1]


def bodies(items, named):
    namers = collections.defaultdict(list)
    for owner, targets in named.items():
        if items[owner][1] in BODIES:
            for target in targets:
                namers[target].append(owner)
    weight = {
        target: math.log(len(items) / len(owners))
        for target, owners in namers.items()
        if len(owners) <= COMMON
    }
    norm = {
        owner: math.sqrt(sum(weight.get(t, 0) ** 2 for t in targets))
        for owner, targets in named.items()
    }
    shared = collections.defaultdict(float)
    count = collections.Counter()
    for target, owners in namers.items():
        if target not in weight:
            continue
        for index, one in enumerate(owners):
            for other in owners[index + 1:]:
                pair = (one, other) if one < other else (other, one)
                shared[pair] += weight[target] ** 2
                count[pair] += 1
    found = []
    for (one, other), dot in shared.items():
        if count[(one, other)] < SHARED or not norm[one] or not norm[other]:
            continue
        sides = (items[one][0] in PROPOSE, items[other][0] in PROPOSE)
        if not any(sides):
            continue
        if one.split(":")[0] == other.split(":")[0]:
            continue
        if one in named[other] or other in named[one]:
            continue
        similarity = dot / (norm[one] * norm[other])
        if similarity >= SIMILAR:
            across = "across" if sides[0] != sides[1] else "checker"
            found.append((across, similarity, count[(one, other)], one, other))
    found.sort(key=lambda row: (row[0], -row[1]))
    print("## 1. Bodies that name the same items of the rules\n")
    print("| side | similarity | shared | one | other |")
    print("|---|---|---|---|---|")
    for across, similarity, shared_count, one, other in found:
        print(
            f"| {across} | {similarity:.2f} | {shared_count} "
            f"| `{items[one][2]}` ({short(one)}) | `{items[other][2]}` ({short(other)}) |"
        )
    print(f"\npairs: {len(found)}")


def names(items, named):
    """A name two crates define, kept where the two bodies share a callee
    of the rules or the name asks a question (`is_`, `has_`, `holds_`,
    `may_`, `can_`): two answers under one name."""
    by_name = collections.defaultdict(list)
    for key, (package, kind, path, parent) in items.items():
        if kind in ("function", "method") and package in PROPOSE | DECIDE:
            name = path.split("::")[-1]
            if len(name) >= 6 and not name.startswith("new"):
                by_name[name].append(key)
    print("\n## 2. One name, two functions\n")
    print("| name | places | callees shared |")
    print("|---|---|---|")
    total = 0
    for name in sorted(by_name):
        keys = by_name[name]
        packages = {items[key][0] for key in keys}
        if len(packages) < 2 or not packages & PROPOSE:
            continue
        shared = 0
        for index, one in enumerate(keys):
            for other in keys[index + 1:]:
                if items[one][0] != items[other][0]:
                    shared = max(shared, len(named[one] & named[other]))
        question = name.startswith(("is_", "has_", "holds_", "may_", "can_"))
        if shared < 2 and not question:
            continue
        total += 1
        places = ", ".join(f"{items[key][0].removeprefix('luminus_')} `{items[key][2]}`" for key in keys)
        print(f"| `{name}` | {places} | {shared} |")
    print(f"\nnames: {total}")


def readers(items, database):
    """Who reads spent and live, by the functions of the search's index."""
    print("\n## 4. Readers of spent and live\n")
    asked = {
        key for key, (package, kind, path, parent) in items.items()
        if kind in ("function", "method")
        and ("luminus_checker_state/src/path_index.rs" in key
             or path in ("unify::live_held", "unify::live_tokens", "unify::spent_whole"))
    }
    by = collections.defaultdict(set)
    for owner, target in database.execute("SELECT owner, target FROM names WHERE view = 'source'"):
        if target in asked and owner in items and "path_index.rs" not in owner:
            by[items[target][2]].add(f"{items[owner][0].removeprefix('luminus_')} `{items[owner][2]}`")
    every = set()
    for target in sorted(by):
        print(f"- `{target}`: {', '.join(sorted(by[target]))}")
        every |= by[target]
    print(f"\nreaders: {len(every)}")


def ways_up(items, database):
    """The functions a top reaches with no keeper of a wait on the way."""
    checker = PROPOSE
    calls = collections.defaultdict(set)
    for owner, target in database.execute("SELECT owner, target FROM names WHERE view = 'source'"):
        if owner in items and target in items:
            if items[owner][0] in checker and items[target][0] in checker:
                if items[owner][1] in BODIES and items[target][1] in BODIES:
                    calls[owner].add(target)
    def named(*paths):
        return [key for key, value in items.items() if value[2] in paths]
    tops = named("definition::statement_ends", "root_module::defined",
                 "statements::statements_and_value")
    kept = set(named("steps::postpone", "waiting::keep", "find_among",
                     "stages::pressed", "checker::failing"))
    keepers = kept | {owner for owner, targets in calls.items() if targets & kept}
    def reach(stop):
        seen, work = set(tops), list(tops)
        while work:
            at = work.pop()
            if at in stop:
                continue
            for next_ in calls[at] - seen:
                seen.add(next_)
                work.append(next_)
        return seen
    print("\n## 5. Ways up to a top\n")
    print(f"tops: {len(tops)}, keepers: {len(keepers)}")
    print(f"reached from a top: {len(reach(set()))}")
    print(f"reached with no keeper on the way: {len(reach(keepers) - keepers)}")


def fields(items):
    of = collections.defaultdict(set)
    for key, (package, kind, path, parent) in items.items():
        if kind == "field" and parent in items and items[parent][1] == "struct":
            name = path.split("::")[-1]
            if not name.isdigit():
                of[parent].add(name)
    found = []
    structs = [key for key in of if len(of[key]) >= 3]
    for one in structs:
        if items[one][0] not in PROPOSE:
            continue
        for other in structs:
            if other == one or items[other][0] == items[one][0]:
                continue
            common = of[one] & of[other]
            if len(common) < 3:
                continue
            similarity = len(common) / len(of[one] | of[other])
            if similarity >= 0.5:
                found.append((similarity, one, other, sorted(common)))
    found.sort(reverse=True)
    print("\n## 3. Fields that mirror\n")
    print("| similarity | one | other | fields in common |")
    print("|---|---|---|---|")
    for similarity, one, other, common in found:
        print(f"| {similarity:.2f} | `{items[one][2]}` | `{items[other][2]}` | {', '.join(common)} |")
    print(f"\npairs: {len(found)}")


if __name__ == "__main__":
    database = connect()
    items, named = load(database)
    bodies(items, named)
    names(items, named)
    fields(items)
    readers(items, database)
    ways_up(items, database)
