"""The measures over the fact base, each a table of `scratchpad/structure/`
for a decision: what to move, merge, split, narrow or make private.

Every table starts with a line `# <what it is>. Measured on <commit>.
<how exact>`, then a line of column names, then rows split by tabs.
`summary.md` gives the headline of each.

- Boundaries (`boundaries.tsv`, `boundary_items.tsv`): for each package
  and each other package whose items it names, how many distinct items,
  by kind, source and tests apart. A facade (`facade.tsv`,
  `facade_names.tsv`): what a package re-exports of others, and how many
  of those names each package that declares it names.
- Public surface (`public_items.tsv`): every item and field more visible
  than its module, by who names it, and what it could be.
- Cycles inside each crate (`module_cycles.tsv`, `module_cuts.tsv`,
  `function_cycles.tsv`, `function_cuts.tsv`): the strongly connected
  components of modules and of items, and the cheapest edges to cut.
- Dependencies (`dependencies.tsv`): what each package declares, and how
  much of it it names.
- The cross-check (`crosscheck.tsv`, `crosscheck_causes.tsv`): the names
  of the compiler against the references of rust-analyzer's index.
- What holds each cycle, the layers and the items that point up
  (`holding.py`); the reach of a change (`reach.py`); who writes each
  field (`writers.py`); the door through `Deref` (`door.py`). A proposal
  is tested by `propose.py`, a command of its own.

Cost: one pass over the names and the uses for each measure, linear in
the facts; the cycles add `graphs.py`.
"""

import collections
import os
import re
import sqlite3

import door
import facts
import graphs
import holding
import reach
import writers

KIND_GROUP = {
    "function": "functions",
    "method": "methods",
    "trait_method": "trait_methods",
    "impl_method": "trait_methods",
    "struct": "types",
    "enum": "types",
    "union": "types",
    "type_alias": "types",
    "foreign_type": "types",
    "trait_assoc_type": "types",
    "impl_assoc_type": "types",
    "trait": "traits",
    "trait_alias": "traits",
    "field": "fields",
    "variant": "variants",
    "constant": "constants",
    "static": "constants",
    "assoc_constant": "constants",
    "trait_assoc_constant": "constants",
    "impl_assoc_constant": "constants",
    "macro": "macros",
}
GROUPS = ["functions", "methods", "trait_methods", "types", "traits", "fields", "variants",
          "constants", "macros"]
# What a visibility of its own can be narrowed on: a variant, an item of a
# trait or of a trait impl takes its visibility from where it is.
SURFACE_KINDS = {"function", "method", "assoc_constant", "struct", "enum", "union", "type_alias",
                 "trait", "trait_alias", "constant", "static", "module", "field"}
MOVABLE_KINDS = {"function", "struct", "enum", "union", "type_alias", "trait", "constant", "static"}
WHOLE_KINDS = {"struct", "enum", "union", "trait", "trait_alias"}
THIN = 5

NAMES = ("Exact for the code `cargo check --workspace --all-targets` compiles: names as the "
         "compiler resolved them, a call through a trait naming the trait's method; what a "
         "derive or an attribute macro generates is not counted; {cfg}.")
USES = ("`unwritten`: items the MIR of the bodies uses and no name writes (a type inferred, a "
        "trait impl a call reaches, an operator), exact for the same code.")


def write_table(folder, name, title, exactness, columns, rows, commit):
    with open(os.path.join(folder, name), "w", encoding="utf-8") as handle:
        handle.write(f"# {title}. Measured on {commit}. {exactness}\n")
        handle.write("\t".join(columns) + "\n")
        for row in rows:
            handle.write("\t".join(str(value) for value in row) + "\n")


class Base:
    """The facts, read once, with the relations every measure asks."""

    def __init__(self, connection, compiler):
        self.meta = dict(connection.execute("SELECT key, value FROM meta"))
        self.items = {row[0]: row for row in connection.execute("SELECT * FROM items")}
        self.units = {row[0]: row for row in connection.execute("SELECT * FROM units")}
        self.owners = facts.Owners(self.items)
        self.impls = {row[0]: row for row in connection.execute("SELECT * FROM impls")}
        self.implements = dict(connection.execute("SELECT item, trait_item FROM implements"))
        self.implementations = collections.defaultdict(set)
        for item, trait_item in self.implements.items():
            self.implementations[trait_item].add(item)
        self.workspace = {name for name, in connection.execute("SELECT name FROM packages WHERE workspace = 1")}
        self.dependencies = list(connection.execute("SELECT package, dependency, kind FROM dependencies"))
        self.declared = collections.defaultdict(lambda: collections.defaultdict(set))
        for package, dependency, kind in self.dependencies:
            self.declared[package][kind].add(dependency)
        self.names = list(connection.execute(
            "SELECT view, owner, package, target, kind, how, sites, by_macro, first_site FROM names"))
        self.uses = list(connection.execute("SELECT view, owner, package, target, kind, how FROM uses"))
        self.writes = list(connection.execute(
            "SELECT view, owner, package, target, how, sites, first_site FROM writes"))
        self.derefs = list(connection.execute("SELECT type, type_package, target, target_package, mutable FROM derefs"))
        self.reexports = list(connection.execute("SELECT * FROM reexports"))
        self.reexporters = collections.defaultdict(set)
        for package, _, _, visibility, target, target_package, _ in self.reexports:
            if visibility == "pub" and target_package != package:
                self.reexporters[target].add(package)
        self.scip_names = list(connection.execute("SELECT view, owner, target, sites, first_site FROM scip_names"))
        self.scip_defined = {key for key, in connection.execute("SELECT key FROM scip_definitions")}
        self.commit = self.meta["commit"]
        self.other_cfgs = count_other_cfgs(compiler)
        self.names_exact = NAMES.format(cfg=(
            "no code is under a `cfg` other than `test`" if not self.other_cfgs
            else f"{self.other_cfgs} `cfg` attributes other than `test` hide code not counted"))

    def place(self, owner):
        """The package, unit and module of an owner."""
        if owner.startswith("mod:"):
            unit, module = owner[4:].split("|", 1)
            return self.units[unit][1], unit, module
        item = self.items.get(owner)
        if item is None:
            return None
        return item[1], item[2], item[5]

    def whole(self, key):
        """What an item is part of: a field's or a variant's type, an
        impl item's self type, a trait item's trait."""
        item = self.items[key]
        kind = item[3]
        parent = item[4]
        if kind in facts.PART_KINDS or kind.startswith("trait_"):
            return parent if parent in self.items else None
        if parent.startswith("impl@") and parent in self.impls:
            self_type = self.impls[parent][1]
            return self_type if self_type in self.items else None
        return None

    def lineage(self, key):
        seen = []
        while key is not None and key not in seen:
            seen.append(key)
            key = self.whole(key)
        return seen

    def declared_for(self, package, view):
        kinds = ("normal", "build") if view == "source" else ("normal", "build", "dev")
        result = set()
        for kind in kinds:
            result |= self.declared[package][kind]
        return result

    def through(self, upper, view, target):
        """The dependency `upper` declares through which it names an
        item: the item's own package, or one that re-exports the item or
        what it is part of; `-` where no declared one does."""
        declared = self.declared_for(upper, view)
        lower = self.items[target][1]
        if lower in declared:
            return lower
        for key in self.lineage(target):
            for reexporter in sorted(self.reexporters.get(key, ())):
                if reexporter in declared:
                    return reexporter
        return "-"

    def display(self, key):
        if key.startswith("mod:"):
            unit, module = key[4:].split("|", 1)
            return f"{unit}::{module}" if module else unit
        item = self.items.get(key)
        if item is None:
            return key
        return f"{item[2]}::{item[8]}"


def count_other_cfgs(compiler):
    """The `cfg` attributes of the sources that are not `test`: the code
    under them is compiled in no build measured. (`cfg!` is an expression,
    whose branches are all compiled.)"""
    pattern = re.compile(r"#!?\[cfg(?:_attr)?\((?!test\))")
    count = 0
    for root, _, files in os.walk(os.path.join(compiler, "crates")):
        for name in files:
            if name.endswith(".rs"):
                with open(os.path.join(root, name), encoding="utf-8") as handle:
                    for line in handle:
                        stripped = line.lstrip()
                        if stripped.startswith("//"):
                            continue
                        count += len(pattern.findall(line))
    return count


# 1. The width of each boundary.

def boundaries(base, folder):
    rows = collections.defaultdict(lambda: {"targets": collections.defaultdict(set), "owners": set(),
                                            "through": set()})
    per_item = collections.defaultdict(lambda: [set(), 0, set()])
    named = set()
    for view, owner, package, target, kind, how, sites, _, _ in base.names:
        if target not in base.items:
            continue
        group = KIND_GROUP.get(base.items[target][3])
        place = base.place(owner)
        if group is None or place is None:
            continue
        upper = place[0]
        lower = base.items[target][1]
        if upper == lower:
            continue
        through = base.through(upper, view, target)
        row = rows[(upper, lower, view)]
        row["targets"][group].add(target)
        row["owners"].add(owner)
        row["through"].add(through)
        entry = per_item[(upper, lower, view, target)]
        entry[0].add(owner)
        entry[1] += sites
        entry[2].add(through)
        named.add((upper, view, target))
    unwritten = collections.defaultdict(set)
    for view, owner, package, target, kind, how in base.uses:
        if target not in base.items or KIND_GROUP.get(base.items[target][3]) is None:
            continue
        place = base.place(owner)
        if place is None or place[0] == base.items[target][1]:
            continue
        if (place[0], view, target) not in named:
            unwritten[(place[0], base.items[target][1], view)].add(target)

    table = []
    for key in sorted(set(rows) | set(unwritten)):
        upper, lower, view = key
        row = rows.get(key)
        targets = row["targets"] if row else {}
        total = sum(len(targets.get(group, ())) for group in GROUPS)
        through = ",".join(sorted(row["through"])) if row else ""
        declared = "declared" if lower in base.declared_for(upper, view) else f"through {through}"
        table.append([upper, lower, view, declared, total]
                     + [len(targets.get(group, ())) for group in GROUPS]
                     + [len(row["owners"]) if row else 0, len(unwritten.get(key, ()))])
    table.sort(key=lambda row: (row[2], -row[4], row[0], row[1]))
    write_table(folder, "boundaries.tsv",
                "For each package (upper) and each package whose items it names (lower): the distinct "
                "items named, by kind, and how many owners of the upper name them", base.names_exact
                + " " + USES, ["upper", "lower", "view", "declared", "items"] + GROUPS
                + ["owners", "unwritten"], table, base.commit)

    items_table = []
    for (upper, lower, view, target), (owners, sites, through) in per_item.items():
        items_table.append([upper, lower, view, base.display(target), base.items[target][3],
                            ",".join(sorted(through)), len(owners), sites])
    items_table.sort(key=lambda row: (row[0], row[1], row[2], -row[6], row[3]))
    write_table(folder, "boundary_items.tsv",
                "Each item a package names of another, with the dependency it is named through and "
                "how many owners name it", base.names_exact,
                ["upper", "lower", "view", "item", "kind", "through", "owners", "sites"],
                items_table, base.commit)
    return table


def facade(base, folder):
    """What each package re-exports of others, and how many of the names
    it offers each package that declares it names: the re-exported items
    and its own exported ones, and apart the parts reached through them
    (fields, variants, methods)."""
    exported = collections.defaultdict(dict)
    for package, module, name, visibility, target, target_package, kind in base.reexports:
        if visibility == "pub" and target_package != package and target in base.items:
            exported[package].setdefault(target, f"{module}::{name}" if module else name)
    named_by = collections.defaultdict(set)
    for view, owner, package, target, kind, how, _, _, _ in base.names:
        if target not in base.items:
            continue
        place = base.place(owner)
        if place is None or place[0] == base.items[target][1]:
            continue
        for key in base.lineage(target):
            named_by[(place[0], view, key)].add(target)
    table = []
    names_table = []
    for facade_package, targets in sorted(exported.items()):
        consumers = sorted(package for package in base.workspace
                           if facade_package in base.declared_for(package, "test"))
        own = {key for key, item in base.items.items()
               if item[2] == facade_package and item[7] == 1 and base.whole(key) is None
               and item[3] not in ("module", "field", "variant")}
        for consumer in consumers:
            for view in ("source", "test"):
                if facade_package not in base.declared_for(consumer, view):
                    continue
                offered = list(targets) + sorted(own)
                named = [key for key in offered if key in named_by.get((consumer, view, key), ())]
                parts = set()
                for key in offered:
                    parts |= named_by.get((consumer, view, key), set()) - {key}
                reexports_named = sum(1 for key in named if key in targets)
                table.append([facade_package, consumer, view, reexports_named, len(targets),
                              len(named) - reexports_named, len(own), len(parts)])
        for target, name in targets.items():
            users = sorted(consumer for consumer in consumers
                           if target in named_by.get((consumer, "source", target), ()))
            test_users = sorted(consumer for consumer in consumers
                                if target in named_by.get((consumer, "test", target), ()))
            names_table.append([facade_package, name, base.display(target), base.items[target][3],
                                base.items[target][1], len(users), ",".join(users), ",".join(test_users)])
    table.sort(key=lambda row: (-row[4], row[0], row[2], -row[3]))
    names_table.sort(key=lambda row: (row[0], -row[5], row[1]))
    write_table(folder, "facade.tsv",
                "For each package that re-exports items of others (facade) and each package that "
                "declares it: how many of the re-exported items it names (of all), how many of the "
                "facade's own exported items (of all, a field, a variant or an item of an impl or a "
                "trait apart), and the parts it names of either (fields, variants, methods)",
                base.names_exact,
                ["facade", "consumer", "view", "reexports_named", "reexports", "own_named", "own",
                 "parts_named"], table, base.commit)
    write_table(folder, "facade_names.tsv",
                "Each name a facade re-exports, and the packages that name it", base.names_exact,
                ["facade", "name", "item", "kind", "defined_in", "consumers", "source_users",
                 "test_users"], names_table, base.commit)
    return table, names_table


# 2. The public surface.

def public_surface(base, folder):
    users = collections.defaultdict(dict)

    def add(target, owner, view, written):
        place = base.place(owner)
        if place is None:
            return
        for key in base.lineage(target):
            entry = users[key].get(owner)
            if entry is None or (written and not entry[1]):
                users[key][owner] = (view, written, place)

    for view, owner, package, target, kind, how, _, _, _ in base.names:
        if target in base.items:
            add(target, owner, view, True)
    for view, owner, package, target, kind, how in base.uses:
        if target in base.items:
            add(target, owner, view, False)

    # What each item names, with what the items of its impls name: what
    # it leans on where it moves.
    names_of = collections.defaultdict(set)
    for view, owner, package, target, kind, how, _, _, _ in base.names:
        if view == "source" and owner in base.items and target in base.items:
            for key in base.lineage(owner):
                names_of[key].add(target)
    table = []
    for key, item in base.items.items():
        _, package, unit, kind, _, module, visibility, exported, path, test_only = item
        if (test_only or kind not in SURFACE_KINDS or visibility == "private"
                or base.units[unit][2] not in ("lib", "bin")):
            continue
        if kind == "field" and item[4] in base.items and base.items[item[4]][3] == "variant":
            continue
        if kind == "module":
            module_path = f"{module}::{path.rsplit('::', 1)[-1]}" if module else path.rsplit("::", 1)[-1]
            scope = module_path
        else:
            scope = module

        def inside(place):
            return place[1] == unit and (scope == "" or place[2] == scope or place[2].startswith(scope + "::"))

        own_module = own_crate = 0
        other_source = set()
        other_test = set()
        written_outside = set()
        for owner, (view, written, place) in users.get(key, {}).items():
            if place[1] == unit:
                if inside(place):
                    own_module += 1
                else:
                    own_crate += 1
                    if written:
                        written_outside.add("crate")
            elif view == "source":
                other_source.add(place[0])
                if written:
                    written_outside.add(place[0])
            else:
                other_test.add(place[1])
        if not users.get(key):
            who = "nobody"
        elif not own_crate and not other_source and not other_test:
            who = "module"
        elif not other_source:
            who = "crate"
        elif len(other_source) == 1:
            who = "one other crate"
        else:
            who = "several crates"
        could_be = ""
        if who == "nobody":
            # No path goes through a module whose items are reached as
            # methods and impls: it stays, private.
            could_be = "private" if kind == "module" else "unused"
        elif who == "module":
            could_be = "private"
        elif who == "crate" and visibility == "pub":
            could_be = "pub(crate)" if not other_test else "pub(crate) but for tests"
        elif who == "one other crate" and not own_crate and not own_module and kind in MOVABLE_KINDS:
            could_be = "move to " + next(iter(other_source))
        unwritten_only = "" if not users.get(key) or written_outside or who in ("module", "nobody") else "yes"
        leans = ""
        if could_be.startswith("move"):
            own = {target for target in names_of.get(key, ()) if base.items[target][2] == unit}
            narrow = sum(1 for target in own if base.items[target][6] != "pub")
            leans = f"{len(own)} ({narrow} not pub)"
        table.append([package, f"{unit}::{path}", kind, visibility, exported, who, could_be,
                      own_module, own_crate, ",".join(sorted(other_source)), ",".join(sorted(other_test)),
                      unwritten_only, leans, key])
    order = {"private": 0, "pub(crate)": 1, "pub(crate) but for tests": 2, "unused": 4}
    table.sort(key=lambda row: (order.get(row[6], 3 if row[6] else 5), row[0], row[1]))
    write_table(folder, "public_items.tsv",
                "Every item and field more visible than its module, by who names or uses it: nobody, "
                "only its module (with the modules under it), only its crate, one other crate, several; "
                "and what it could be. `could_be` is `private`, `pub(crate)`, `pub(crate) but for "
                "tests` (integration tests or other crates' tests name it), `move to <crate>` (named "
                "by that crate alone) or `unused` (a module no path names could be private). `unwritten_only` is `yes` where only a use no name "
                "writes keeps it visible outside its crate. `leans_on`, for an item that could move: "
                "the items of its own crate it and its impls name, and how many of them are not `pub`. "
                "A name in a `use` counts: a re-export needs what it re-exports visible where it is",
                base.names_exact + " " + USES,
                ["package", "item", "kind", "visibility", "exported", "who", "could_be", "users_in_module",
                 "users_in_crate", "other_crates", "tests_outside", "unwritten_only", "leans_on", "key"],
                table, base.commit)
    return table


# 3. Cycles inside each crate.

def crate_graphs(base):
    """For each library and binary: the graph of its modules, weighted by
    the distinct pairs of items that name across, and the graph of its
    items, weighted by the places one names the other."""
    modules = collections.defaultdict(lambda: collections.defaultdict(set))
    functions = collections.defaultdict(collections.Counter)
    recursive = collections.defaultdict(set)
    for view, owner, package, target, kind, how, sites, _, _ in base.names:
        if view != "source" or how == "use" or target not in base.items:
            continue
        if base.items[target][3] == "module":
            continue
        place = base.place(owner)
        if place is None or place[1] != base.items[target][2]:
            continue
        unit = place[1]
        if base.units[unit][2] not in ("lib", "bin"):
            continue
        target_module = base.items[target][5]
        if place[2] != target_module:
            modules[unit][(place[2], target_module)].add((owner, target))
        if owner in base.items:
            whole = base.owners.owner(target)
            if whole == owner:
                if base.items[owner][3] in facts.BODY_KINDS:
                    recursive[unit].add(owner)
                continue
            functions[unit][(owner, whole)] += sites
    for view, owner, package, target, kind, how in base.uses:
        if view != "source" or how not in ("function", "impl_function") or target not in base.items:
            continue
        if owner not in base.items or base.items[owner][2] != base.items[target][2]:
            continue
        unit = base.items[owner][2]
        if base.units[unit][2] not in ("lib", "bin"):
            continue
        whole = base.owners.owner(target)
        if whole == owner:
            recursive[unit].add(owner)
        elif (owner, whole) not in functions[unit]:
            functions[unit][(owner, whole)] = 1
    return modules, functions, recursive


def cycles(base, folder):
    modules, functions, recursive = crate_graphs(base)
    module_rows = []
    module_cut_rows = []
    function_rows = []
    function_cut_rows = []
    for unit in sorted(set(modules) | set(functions)):
        weights = {edge: len(pairs) for edge, pairs in modules[unit].items()}
        successors = collections.defaultdict(list)
        for source, target in weights:
            successors[source].append(target)
        nodes = sorted({node for edge in weights for node in edge})
        found = sorted((sorted(component) for component in graphs.components(nodes, successors)
                        if len(component) > 1), key=lambda component: (-len(component), component))
        for number, component in enumerate(found, start=1):
            members = set(component)
            inner = {edge: weight for edge, weight in weights.items()
                     if edge[0] in members and edge[1] in members}
            edges, total, exact, bound = graphs.cut(component, inner)[1:]
            module_rows.append([unit, number, len(component), len(inner), total,
                                "exact" if exact else "heuristic", bound,
                                ",".join(module or "(root)" for module in component)])
            for source, target, weight in edges:
                examples = sorted(modules[unit][(source, target)])[:3]
                module_cut_rows.append([unit, number, source or "(root)", target or "(root)", weight,
                                        "; ".join(f"{base.display(owner)} -> {base.display(item)}"
                                                  for owner, item in examples)])

        weights = dict(functions[unit])
        successors = collections.defaultdict(list)
        for source, target in weights:
            successors[source].append(target)
        nodes = sorted({node for edge in weights for node in edge})
        found = sorted((sorted(component) for component in graphs.components(nodes, successors)
                        if len(component) > 1), key=lambda component: (-len(component), component))
        for number, component in enumerate(found, start=1):
            members = set(component)
            inner = {edge: weight for edge, weight in weights.items()
                     if edge[0] in members and edge[1] in members}
            edges, total, exact, bound = graphs.cut(component, inner)[1:]
            modules_of = collections.Counter(base.items[node][5] or "(root)" for node in component)
            function_rows.append([unit, number, len(component), len(inner), total,
                                  "exact" if exact else "heuristic", bound,
                                  ",".join(f"{module}:{count}" for module, count in modules_of.most_common()),
                                  ",".join(base.items[node][8] for node in component)])
            for source, target, weight in edges:
                function_cut_rows.append([unit, number, base.items[source][8], base.items[target][8],
                                          weight, source])
        function_rows.append([unit, 0, len(recursive[unit]), 0, 0, "", 0, "",
                              ",".join(sorted(base.items[node][8] for node in recursive[unit]))])
    exactness = (base.names_exact + " Edges are the names an item's code writes (types as well as "
                 "calls), with the calls the MIR makes to an impl's method through a trait at "
                 "function grain. A cut is exact where `cut` says so: up to "
                 f"{graphs.EXACT_NODES} nodes by the program over subsets, above by Baharev et al.'s "
                 "lazy covers when they end in budget. Where it says `heuristic` (Eades-Lin-Smyth then "
                 "sifting), `lower_bound` bounds any cut, so the least cut lies between the two.")
    write_table(folder, "module_cycles.tsv",
                "The strongly connected components of the modules of each crate: an edge is a module "
                "whose items name items of another, weighted by the distinct pairs of items; the "
                "weight of the cheapest cut that breaks every cycle", exactness,
                ["unit", "component", "modules", "edges", "cut_weight", "cut", "lower_bound", "members"],
                module_rows, base.commit)
    write_table(folder, "module_cuts.tsv",
                "The edges of each module cut: from, to, the pairs of items it carries, and three of "
                "them", exactness, ["unit", "component", "from", "to", "pairs", "examples"],
                module_cut_rows, base.commit)
    write_table(folder, "function_cycles.tsv",
                "The strongly connected components of the items of each crate (functions, methods and "
                "the types they name; a field is its type's, an item nested in a body the body's), "
                "with the modules they span; component 0 lists the functions that call themselves",
                exactness, ["unit", "component", "items", "edges", "cut_weight", "cut", "lower_bound",
                            "modules", "members"], function_rows, base.commit)
    write_table(folder, "function_cuts.tsv",
                "The edges of each item cut: the caller, the item it names, and the places it names it",
                exactness, ["unit", "component", "from", "to", "places", "from_key"],
                function_cut_rows, base.commit)
    return module_rows, function_rows


# 4. Dependencies declared and not used, and thin edges.

def dependencies(base, folder):
    writes = collections.defaultdict(set)
    attributed = collections.defaultdict(set)
    for view, owner, package, target, kind, how, _, _, _ in base.names:
        place = base.place(owner)
        if place is None:
            continue
        writes[(place[0], package, view)].add(owner)
        if target in base.items and base.items[target][1] != place[0]:
            if KIND_GROUP.get(base.items[target][3]) is None:
                continue
            attributed[(place[0], base.through(place[0], view, target), view)].add(target)
    table = []
    for package, dependency, kind in sorted(base.dependencies):
        source_owners = writes.get((package, dependency, "source"), set())
        test_owners = writes.get((package, dependency, "test"), set())
        source_items = attributed.get((package, dependency, "source"), set())
        test_items = attributed.get((package, dependency, "test"), set())
        if not source_owners and not test_owners:
            verdict = "unused"
        elif kind == "normal" and not source_owners:
            verdict = "tests only"
        elif dependency in base.workspace and kind == "normal" and len(source_items) <= THIN:
            verdict = "thin"
        else:
            verdict = ""
        thin_items = ""
        if verdict == "thin":
            thin_items = "; ".join(sorted(base.display(item) for item in source_items))
        table.append([package, dependency, kind, int(dependency in base.workspace), len(source_owners),
                      len(source_items), len(test_owners), len(test_items), verdict, thin_items])
    table.sort(key=lambda row: ({"unused": 0, "tests only": 1, "thin": 2}.get(row[8], 3), row[0], row[1]))
    write_table(folder, "dependencies.tsv",
                "Each dependency a package declares: how many of its owners write a name of it (any "
                "path, a macro called, a `use`), how many distinct items they name through it, source "
                f"and tests apart, and a verdict: `unused`, `tests only` (a normal dependency only "
                f"tests name), `thin` (at most {THIN} items named by the source, listed)",
                base.names_exact, ["package", "dependency", "kind", "workspace", "source_owners",
                                   "source_items", "test_owners", "test_items", "verdict", "thin_items"],
                table, base.commit)
    return table


# The cross-check: the compiler's names against rust-analyzer's index.

def crosscheck(base, folder):
    compiler = {}
    for view, owner, package, target, kind, how, sites, by_macro, first in base.names:
        if target not in base.items or base.items[target][3] == "module":
            continue
        entry = compiler.setdefault((owner, target), [0, 0, first, set(), view])
        entry[0] += sites
        entry[1] += by_macro
        entry[3].add(how)
    index = {}
    for view, owner, target, sites, first in base.scip_names:
        if target not in base.items or base.items[target][3] == "module":
            continue
        index[(owner, target)] = (sites, first, view)
    mir = {(owner, target) for _, owner, _, target, _, _ in base.uses}
    named_targets = collections.defaultdict(set)
    for owner, target in compiler:
        named_targets[target].add(owner)
    indexed_targets = collections.defaultdict(set)
    for owner, target in index:
        indexed_targets[target].add(owner)

    def defined_by_index(key):
        return key.startswith("mod:") or key in base.scip_defined

    def compiler_found(pair):
        owner, target = pair
        if pair in index:
            return True
        return any((owner, item) in index for item in base.implementations.get(target, ()))

    def index_found(pair):
        owner, target = pair
        if pair in compiler or pair in mir:
            return True
        implemented = base.implements.get(target)
        return implemented is not None and (owner, implemented) in compiler

    totals = collections.defaultdict(lambda: [0, 0, 0, 0])
    causes = collections.defaultdict(lambda: [0, []])
    for pair, (sites, by_macro, first, hows, view) in compiler.items():
        place = base.place(pair[0])
        package = place[0] if place else "?"
        found = compiler_found(pair)
        for key in (package, "(all)"):
            totals[key][0] += 1
            totals[key][1] += 0 if found else 1
        if found:
            continue
        owner, target = pair
        if not defined_by_index(target) or not defined_by_index(owner):
            cause = "an item the index does not define (made by a macro, a tuple field, `const _`)"
        elif "macro" in hows:
            cause = "a macro called"
        elif by_macro == sites:
            cause = "every place written by a macro"
        elif indexed_targets.get(target):
            cause = "the index names the item from other owners"
        else:
            cause = "other"
        entry = causes[("index misses", cause)]
        entry[0] += 1
        if len(entry[1]) < 5:
            entry[1].append(f"{first} {base.display(owner)} -> {base.display(target)}")
    for pair, (sites, first, view) in index.items():
        place = base.place(pair[0])
        package = place[0] if place else "?"
        found = index_found(pair)
        for key in (package, "(all)"):
            totals[key][2] += 1
            totals[key][3] += 0 if found else 1
        if found:
            continue
        owner, target = pair
        kind = base.items[target][3]
        parent = base.items[target][4]
        if kind in ("trait_assoc_type", "impl_assoc_type"):
            cause = "an associated type named through `Self` or a parameter in a signature"
        elif parent in base.items and base.items[parent][3] in facts.BODY_KINDS:
            cause = "an item nested in a body, whose symbol the index gives another of its name"
        elif kind.startswith("impl_"):
            cause = "an item of a trait impl the index resolves a call to"
        elif named_targets.get(target):
            cause = "the compiler names the item from other owners"
        else:
            cause = "other"
        entry = causes[("compiler misses", cause)]
        entry[0] += 1
        if len(entry[1]) < 5:
            entry[1].append(f"{first} {base.display(owner)} -> {base.display(target)}")
    table = []
    for package, (count, missed, indexed, unmatched) in sorted(totals.items()):
        table.append([package, count, missed, f"{100 * missed / count:.2f}" if count else "",
                      indexed, unmatched, f"{100 * unmatched / indexed:.2f}" if indexed else ""])
    write_table(folder, "crosscheck.tsv",
                "The names of the compiler against the references of rust-analyzer's index, by the "
                "package of the owner: distinct pairs (owner, item named) of each source, and what share "
                "of each the other does not have. A trait's method the compiler names matches the "
                "method of an impl the index resolves the call to, and the index's pair matches a use "
                "of the MIR",
                "Both sources count the same code (the index sees what rust-analyzer's cfg enables: "
                "`test` on); a module named is left out.",
                ["package", "compiler_pairs", "index_misses", "index_miss_percent", "index_pairs",
                 "compiler_misses", "compiler_miss_percent"], table, base.commit)
    cause_rows = []
    for (direction, cause), (count, examples) in sorted(causes.items(), key=lambda entry: (entry[0][0], -entry[1][0])):
        total = totals["(all)"][0] if direction == "index misses" else totals["(all)"][2]
        cause_rows.append([direction, cause, count, f"{100 * count / total:.2f}", " | ".join(examples)])
    write_table(folder, "crosscheck_causes.tsv",
                "What each source misses of the other, by cause, with the share of all its pairs and "
                "five examples (first place, owner -> item)", "Causes are read from the facts: exact.",
                ["direction", "cause", "pairs", "percent", "examples"], cause_rows, base.commit)

    unwritten = collections.Counter()
    used = collections.Counter()
    for _, owner, _, target, _, _ in base.uses:
        if target not in base.items:
            continue
        group = KIND_GROUP.get(base.items[target][3], "other")
        used[group] += 1
        if (owner, target) not in compiler:
            unwritten[group] += 1
    return table, cause_rows, used, unwritten


def summary(base, folder, results, deeper):
    boundary_rows, facade_rows, public_rows, module_rows, function_rows, dependency_rows, check = results
    lines = [
        "# The structure of the compiler, measured",
        "",
        f"Measured on {base.commit} ({base.meta['measured']}) by `python3 tools/structure/structure.py`, "
        f"from {base.meta['rustc']} (the compiler's own account, through `tools/structure/driver`) "
        f"and {base.meta['rust-analyzer']} (its index, the second source). The fact base is "
        "`compiler/target/structure/facts.sqlite` (`tools/structure/facts.py` gives its tables).",
        "",
        "## How exact",
        "",
        base.names_exact,
        "",
    ]
    check_rows, cause_rows, used, unwritten = check
    overall = next(row for row in check_rows if row[0] == "(all)")
    lines += [
        f"Against the index: of {overall[1]} pairs (owner, item named) of the compiler, the index "
        f"misses {overall[2]} ({overall[3]}%); of its {overall[4]} pairs, the compiler misses "
        f"{overall[5]} ({overall[6]}%). Causes in `crosscheck_causes.tsv`, by package in "
        "`crosscheck.tsv`.",
        "",
        "Uses no name writes, which the measures report as `unwritten`: "
        + ", ".join(f"{group} {unwritten[group]} of {used[group]}" for group in sorted(used)) + " pairs.",
        "",
        "## 1. Boundaries",
        "",
        "The widest, source only (`boundaries.tsv`):",
        "",
    ]
    for row in [row for row in boundary_rows if row[2] == "source"][:10]:
        lines.append(f"- {row[0]} -> {row[1]} ({row[3]}): {row[4]} items, "
                     + ", ".join(f"{group} {value}" for group, value in zip(GROUPS, row[5:14]) if value))
    lines += ["", f"Facades of more than {THIN} re-exports (`facade.tsv`), source:", ""]
    for row in facade_rows:
        if row[2] == "source" and row[4] > THIN:
            lines.append(f"- {row[1]} names {row[3]} of the {row[4]} items {row[0]} re-exports and "
                         f"{row[5]} of its {row[6]} own exported items; {row[7]} parts of them")
    counts = collections.Counter(row[6] or "keep" for row in public_rows)
    who = collections.Counter(row[5] for row in public_rows)
    lines += [
        "",
        "## 2. Public surface",
        "",
        f"{len(public_rows)} items and fields more visible than their module (`public_items.tsv`). "
        "Who names or uses them: " + ", ".join(f"{name} {count}" for name, count in who.most_common()) + ".",
        "What they could be: " + ", ".join(
            f"{name} {count}" for name, count in counts.most_common() if not name.startswith("move")) +
        f", moved to their one user {sum(count for name, count in counts.items() if name.startswith('move'))}.",
        "",
        "## 3. Cycles",
        "",
        "Modules (`module_cycles.tsv`):",
        "",
    ]
    for row in module_rows:
        lines.append(f"- {row[0]}: {row[2]} modules in a cycle, cut {row[4]} pairs ({row[5]}"
                     + (f", at least {row[6]}" if row[5] == "heuristic" else "") + ")")
    lines += ["", "Items, components of more than 10 (`function_cycles.tsv`):", ""]
    for row in function_rows:
        if row[1] and row[2] > 10:
            lines.append(f"- {row[0]}: {row[2]} items, {row[3]} edges, cut {row[4]} places ({row[5]}"
                         + (f", at least {row[6]}" if row[5] == "heuristic" else "") + f"), over {row[7]}")
    lines += ["", "## 4. Dependencies", "", "`dependencies.tsv`:", ""]
    for row in dependency_rows:
        if row[8]:
            lines.append(f"- {row[0]} -> {row[1]} ({row[2]}): {row[8]}" + (f": {row[9]}" if row[9] else ""))
    lines += deeper_summary(base, deeper)
    with open(os.path.join(folder, "summary.md"), "w", encoding="utf-8") as handle:
        handle.write("\n".join(lines) + "\n")


def deeper_summary(base, deeper):
    (causes, spread, layering, components), reached, written, doors = deeper
    cause_rows, _ = causes
    layer_rows, upward_rows = layering
    component_rows, step_rows = components
    reach_rows, _, _, fixes_by_kind = reached
    field_rows, difference_rows = written
    door_rows, _ = doors
    lines = ["", "## 5. What holds each cycle", "",
             "Module cycles by cause (`cycle_causes.tsv`): pairs inside one type, through a type whose "
             "methods sit in several modules, and separate; the modules left in cycles once the first, "
             "then the first two, are set aside:", ""]
    for row in cause_rows:
        if row[2] >= 5:
            lines.append(f"- {row[0]}: {row[2]} modules, {row[3]} pairs: one type {row[4]}, through a type "
                         f"{row[5]}, separate {row[6]}; cut {row[7]}. Without one type: {row[9]} modules, "
                         f"cut {row[10]}. Only separate: {row[12]} modules, cut {row[13]}.")
    lines += ["", "Layers (`layering.tsv`, `module_layers.tsv`), and the items the greedy pick needs to end "
              "half, 80% and all of the pairs that point up (`upward_items.tsv`):", ""]
    for row in layer_rows:
        if row[4]:
            lines.append(f"- {row[0]}: {row[1]} modules in {row[2]} layers; {row[4]} of {row[3]} pairs point "
                         f"up ({row[5]}); items {row[6]} / {row[7]} / {row[8]} of {row[9]}.")
    lines += ["", "Item components of 10 or more (`item_components.tsv`), and the shared edges that, "
              "removed one by one, leave none above half (`item_unravel.tsv`):", ""]
    steps = collections.defaultdict(list)
    for row in step_rows:
        steps[(row[0], row[1])].append(f"`{row[3].split('::')[-1]}` -> `{row[4].split('::')[-1]}`")
    for row in component_rows:
        if row[2] >= 10:
            lines.append(f"- {row[0]} #{row[1]}: {row[2]} items, cut {row[4]} places on {row[7]} edges "
                         f"({row[5]}); halved by {row[8] or '-'} edges ("
                         + ", ".join(steps[(row[0], row[1])]) + f"), leaving {row[9] or 'none'}.")
    lines += ["", "## 6. The reach of a change", "", "`reach.tsv`, `reach_modules.tsv`, `reach_items.tsv`. "
              "Compare within one grain:", ""]
    for row in reach_rows:
        lines.append(f"- {row[0]} grain: {row[1]} nodes, {row[2]} edges, propagation cost {row[3]}%. Core "
                     f"{row[4]} ({row[5]}%), next {row[6]}: {row[7]}. Core packages: {row[-1]}.")
    if fixes_by_kind is None:
        lines += ["", "The column `fixes` is `-`: `history.md` is not here."]
    else:
        lines += ["", "The fixes of `history.md` by kind of module: a fix commit counts once in each "
                  "module where it changed code, so a fix of three modules counts three times, and the "
                  "rate is per thousand lines of the modules' files:", ""]
        for name, modules, size, fixes in fixes_by_kind:
            lines.append(f"- {name}: {modules} modules, {size} lines, {fixes} fixes by module, "
                         f"{round(1000 * fixes / size, 2) if size else 0} per thousand lines")
    lines += ["", "## 7. Who writes each field", "",
              "`field_writers.tsv`; the fields written from the most crates and modules:", ""]
    for row in field_rows[:8]:
        lines.append(f"- {row[1]}.{row[2]} ({row[0]}, `{row[3]}`): {row[4]} functions ({row[5]} assign, "
                     f"{row[6]} borrow) in {row[8]} modules of {row[9]} crates")
    verdicts = collections.Counter(row[-1].split(":")[0] for row in difference_rows)
    lines += ["", "Against `state.md` (`field_writers_against_state.tsv`): "
              + ", ".join(f"{name} {count}" for name, count in verdicts.most_common()) + ".", "",
              "## 8. The door through `Deref`", "", "`door.tsv`: for each crate, the `pub` methods of the "
              "layers of other crates its types reach by `Deref`, and those it calls:", ""]
    totals = collections.defaultdict(lambda: [0, 0, 0])
    for row in door_rows:
        entry = totals[row[0]]
        entry[0] += row[8]
        entry[1] += row[9]
        entry[2] += 1
    for package, (callable_count, called, layer_count) in sorted(totals.items()):
        lines.append(f"- {package}: {layer_count} layers below, {callable_count} methods callable, "
                     f"{called} called ({round(100 * called / callable_count) if callable_count else 0}%)")
    lines += ["", "## 9. A proposal tested", "",
              "`python3 tools/structure/propose.py <assignment> [--out <file.md>]` (its first lines say the "
              "format). An example and its result: `proposal_typing_layers.txt`, `proposal_typing_layers.md`."]
    return lines


def write_all(database, folder, compiler):
    os.makedirs(folder, exist_ok=True)
    connection = sqlite3.connect(database)
    base = Base(connection, compiler)
    connection.close()
    boundary_rows = boundaries(base, folder)
    facade_rows, _ = facade(base, folder)
    public_rows = public_surface(base, folder)
    module_rows, function_rows = cycles(base, folder)
    dependency_rows = dependencies(base, folder)
    check = crosscheck(base, folder)
    modules, functions, _ = crate_graphs(base)
    held = holding.write(base, folder, modules, functions)
    reached = reach.write(base, folder)
    written = writers.write(base, folder)
    doors = door.write(base, folder)
    summary(base, folder, (boundary_rows, facade_rows, public_rows, module_rows, function_rows,
                           dependency_rows, check), (held, reached, written, doors))
