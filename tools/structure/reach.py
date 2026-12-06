"""The reach of a change (measure 6), at module grain and at item grain.

The method is MacCormack, Rusnak and Baldwin's (2006) and Baldwin,
MacCormack and Rusnak's "Hidden structure" (2014):

- A depends on B where code of A names or uses an item of B (the names of
  the compiler and the uses of the MIR, the source of libraries and
  binaries). A change to B can reach A.
- The visibility matrix is the reach of each node, itself included.
  Visibility fan-in (VFI) of a node: how many nodes depend on it, directly
  or not, itself included: how much a change to it can affect. Visibility
  fan-out (VFO): how many it depends on: how much can affect it.
- Propagation cost: ΣVFO / N², the share of the system a change reaches
  on average. Lakos's cumulative component dependency (1996) is ΣVFO.
- Cyclic groups are the strongly connected components; the largest is
  the Core. A node is `core`, `shared` (VFI ≥ the Core's, VFO less),
  `control` (VFI less, VFO ≥ the Core's) or `periphery` (both less). The
  architecture is core-periphery where the Core holds more than 6% of the
  nodes and 50% more than the next group (borderline between 4% and 6%),
  multi-core where it does not lead by 50%, hierarchical below 4%:
  thresholds the paper set on C and C++ files, read here as a
  description.

Module grain: a node is a module of a library or a binary. Item grain: a
node is an item (a body or a type; a field is its type's, an item nested
in a body the body's). The two are not compared: a share at one grain
says nothing of the other.

Where a change lands is the history's: `scratchpad/structure/history.md`
holds one row per fix, read by hand, and `history.py` beside it says
where each landed (the files where the fix changed a line of code). The
column `fixes` counts, for each module, the fix commits that landed in
one of its files, leaving out the classes that fix no defect of the
compiler. A file is a module's where the compiler puts the module's
items; a file gone since the history was taken counts for no module, and
the table's first line says how many. Without `history.md` the column is
`-`. Beside it, `lines` are the lines of the module's files, and the
summary gives the fixes per thousand lines by kind of module.

Cost: the reach of `graphs.reach`, O(e n / w) time and O(n² / w) bits;
one `git show` for each fix of the history.
"""

import collections
import importlib.util
import os

import graphs
import measures

KINDS = ("core", "shared", "control", "periphery")


def graphs_of(base):
    """The dependencies between modules and between items, across the
    workspace."""
    module_edges = set()
    item_edges = set()
    modules = set()
    items = set()

    def unit_kind(unit):
        return base.units[unit][2]

    for key, item in base.items.items():
        if item[9] or unit_kind(item[2]) not in ("lib", "bin"):
            continue
        modules.add((item[2], item[5]))
        if base.owners.owner(key) == key and item[3] not in ("module", "macro"):
            items.add(key)

    def add(owner, target):
        if target not in base.items:
            return
        target_item = base.items[target]
        if target_item[9] or unit_kind(target_item[2]) not in ("lib", "bin") or target_item[3] == "module":
            return
        place = base.place(owner)
        if place is None or unit_kind(place[1]) not in ("lib", "bin"):
            return
        source_module = (place[1], place[2])
        target_module = (target_item[2], target_item[5])
        if source_module != target_module:
            module_edges.add((source_module, target_module))
        whole = base.owners.owner(target)
        if owner in items and whole in items and owner != whole:
            item_edges.add((owner, whole))

    for view, owner, package, target, kind, how, _, _, _ in base.names:
        if view == "source" and how != "use":
            add(owner, target)
    for view, owner, package, target, kind, how in base.uses:
        if view == "source":
            add(owner, target)
    return sorted(modules), module_edges, sorted(items), item_edges


def visibility(nodes, edges):
    successors = collections.defaultdict(list)
    predecessors = collections.defaultdict(list)
    for source, target in edges:
        successors[source].append(target)
        predecessors[target].append(source)
    fan_out, found = graphs.reach(nodes, successors)
    fan_in, _ = graphs.reach(nodes, predecessors)
    groups = sorted((component for component in found if len(component) > 1), key=len, reverse=True)
    return fan_in, fan_out, groups


def classify(nodes, fan_in, fan_out, groups):
    count = len(nodes)
    core = set(groups[0]) if groups else set()
    next_size = len(groups[1]) if len(groups) > 1 else 0
    if core:
        anchor = next(iter(core))
        core_in, core_out = fan_in[anchor], fan_out[anchor]
    else:
        core_in = core_out = count + 1
    kind = {}
    for node in nodes:
        if node in core:
            kind[node] = "core"
        elif fan_in[node] >= core_in:
            kind[node] = "shared"
        elif fan_out[node] >= core_out:
            kind[node] = "control"
        else:
            kind[node] = "periphery"
    share = len(core) / count if count else 0
    if share < 0.04:
        architecture = "hierarchical"
    elif next_size and len(core) < 1.5 * next_size:
        architecture = "multi-core"
    elif share <= 0.06:
        architecture = "borderline core-periphery"
    else:
        architecture = "core-periphery"
    cost = sum(fan_out.values()) / (count * count) if count else 0
    return kind, {"nodes": count, "core": len(core), "next": next_size, "cost": cost,
                  "architecture": architecture, "core_in": core_in if core else 0,
                  "core_out": core_out if core else 0}


def percent(part, whole):
    return round(100 * part / whole, 1) if whole else 0


def module_files(base):
    """The file of each module of the libraries and binaries, from the root
    of the repository: the file of its items nearest the module's root (an
    inline module is a longer path in the same file)."""
    file_module = {}
    for key, item in base.items.items():
        if key.startswith("mod:") or item[9] or base.units[item[2]][2] not in ("lib", "bin"):
            continue
        path = "compiler/" + key.split(":", 1)[0]
        node = (item[2], item[5])
        if path not in file_module or len(node[1]) < len(file_module[path][1]):
            file_module[path] = node
    return file_module


def history(file_module, folder):
    """The fix commits that landed in each module, by `history.py`'s rows
    and its reading of where a fix changed code; `None` without the
    history. Returns the counts, the fixes read, and the files a fix
    changed that no module of the fact base holds."""
    script = os.path.join(folder, "history.py")
    if not os.path.exists(os.path.join(folder, "history.md")) or not os.path.exists(script):
        return None
    specification = importlib.util.spec_from_file_location("structure_history", script)
    module = importlib.util.module_from_spec(specification)
    specification.loader.exec_module(module)
    fixes = collections.Counter()
    read = 0
    lost = set()
    for row in module.rows():
        if row["class"] in module.NO_DEFECT:
            continue
        read += 1
        landed = set()
        for path in module.changed_files(row["hash"]):
            if path in file_module:
                landed.add(file_module[path])
            else:
                lost.add(path)
        fixes.update(landed)
    return fixes, read, sorted(lost)


def write(base, folder):
    modules, module_edges, items, item_edges = graphs_of(base)
    root = os.path.dirname(os.path.dirname(os.path.abspath(folder)))
    file_module = module_files(base)
    lines = collections.Counter()
    for path, node in file_module.items():
        with open(os.path.join(root, path), encoding="utf-8") as handle:
            lines[node] += sum(1 for _ in handle)
    # `history.py` reads its table and git from the root of the repository.
    previous = os.getcwd()
    os.chdir(root)
    try:
        landed = history(file_module, folder)
    finally:
        os.chdir(previous)
    if landed is None:
        fixes_note = ("`fixes` is `-`: `history.md`, which gives where fixes land, is not in "
                      "`scratchpad/structure/`.")
    else:
        fixes, read, lost = landed
        fixes_note = (f"`fixes`: the {read} fix commits of `history.md` (the classes that fix a defect of "
                      f"the compiler) that changed code in the module, by `history.py`; "
                      f"{len(lost)} files they changed are no module at {base.commit}.")
    exactness = (base.names_exact + " Reach is exact for these edges: a dependency is any name or MIR "
                 "use, whether or not a change would in fact pass through it, so the reach is an upper "
                 "bound on what a change affects. " + fixes_note)
    summary = []
    module_in, module_out, module_groups = visibility(modules, module_edges)
    module_kind, module_stats = classify(modules, module_in, module_out, module_groups)
    count = len(modules)
    rows = []
    for node in modules:
        rows.append([f"{node[0]}::{node[1]}" if node[1] else node[0], base.units[node[0]][1],
                     module_in[node], percent(module_in[node], count), module_out[node],
                     percent(module_out[node], count), module_kind[node], lines[node],
                     "-" if landed is None else fixes[node]])
    rows.sort(key=lambda row: (-row[2], row[4], row[0]))
    measures.write_table(
        folder, "reach_modules.tsv",
        "The reach of a change, module by module across the workspace: how many modules a change to "
        "this one can affect (VFI, itself included) and how many can affect it (VFO), as counts and "
        "shares, its kind against the Core (Baldwin et al. 2014), the lines of its files, and the fixes "
        "that landed in it",
        exactness, ["module", "package", "affects", "affects_percent", "affected_by",
                    "affected_by_percent", "kind", "lines", "fixes"], rows, base.commit)
    item_in, item_out, item_groups = visibility(items, item_edges)
    item_kind, item_stats = classify(items, item_in, item_out, item_groups)
    item_count = len(items)
    item_rows = []
    for node in items:
        item = base.items[node]
        item_rows.append([base.display(node), item[3], item[1], item[5] or "(root)", item_in[node],
                          percent(item_in[node], item_count), item_out[node],
                          percent(item_out[node], item_count), item_kind[node]])
    item_rows.sort(key=lambda row: (-row[4], row[6], row[0]))
    measures.write_table(
        folder, "reach_items.tsv",
        "The reach of a change, item by item across the workspace (bodies and types; a field is its "
        "type's): how many items a change to it can affect and how many can affect it, and its kind "
        "against the Core of the item graph",
        exactness, ["item", "kind", "package", "module", "affects", "affects_percent", "affected_by",
                    "affected_by_percent", "group"], item_rows, base.commit)
    for grain, stats, kind, groups, nodes, fan_in, edges in (
            ("module", module_stats, module_kind, module_groups, modules, module_in, module_edges),
            ("item", item_stats, item_kind, item_groups, items, item_in, item_edges)):
        kinds = collections.Counter(kind.values())
        if groups:
            core_packages = collections.Counter(
                (node[0] if grain == "module" else base.items[node][1]) for node in groups[0])
        else:
            core_packages = collections.Counter()
        summary.append([grain, stats["nodes"], len(edges), round(100 * stats["cost"], 1), stats["core"],
                        percent(stats["core"], stats["nodes"]), stats["next"], stats["architecture"],
                        stats["core_in"], stats["core_out"]] + [kinds[name] for name in KINDS] + [
            ",".join(f"{package}:{number}" for package, number in core_packages.most_common(12))])
    measures.write_table(
        folder, "reach.tsv",
        "The reach of a change at each grain: nodes, edges, propagation cost (the mean share of the "
        "nodes a change reaches, in percent), the Core (the largest cyclic group) and the next group, "
        "the architecture by Baldwin et al.'s thresholds, the Core's VFI and VFO, the nodes of each "
        "kind, and the Core's packages. Compare within one grain only",
        exactness, ["grain", "nodes", "edges", "propagation_cost_percent", "core", "core_percent",
                    "next_group", "architecture", "core_affects", "core_affected_by"]
        + list(KINDS) + ["core_packages"], summary, base.commit)
    fixes_by_kind = None
    if landed is not None:
        by_kind = collections.defaultdict(lambda: [0, 0, 0])
        for node in modules:
            entry = by_kind[module_kind[node]]
            entry[0] += 1
            entry[1] += lines[node]
            entry[2] += fixes[node]
        fixes_by_kind = [(name, *by_kind[name]) for name in KINDS if by_kind[name][0]]
    return summary, rows, item_rows, fixes_by_kind
