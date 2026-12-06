"""What holds each large cycle of a crate together (measure 5).

- The causes of each module cycle (`cycle_causes.tsv`, `spread_types.tsv`).
  A pair of items that crosses modules is `one type` where both are parts
  of one struct, enum or union (its methods, its fields, the type), `through
  a type` where one end is a part of a type whose methods sit in two
  modules or more and the other is not, and `separate` otherwise. The
  "class extension" of Laval and Ducasse's eDSM (2014) is the first kind:
  a method written in another module than its type. The table gives each
  component's weight by cause, and the modules left in cycles, with their
  cut, once the pairs of the first kind, then of the first two, are set
  aside. A cycle that the first removal ends is cut by splitting the type
  or its state, not by moving a function.
- The edges many cycles share (`shared_edges.tsv`): the cover of each
  component by a shortest cycle through each edge (Falleri et al. 2011),
  and how many of those cycles pass through each edge (the shared edge of
  Laval, Denier and Ducasse's CycleTable, 2009).
- An order of each crate's modules into layers (`module_layers.tsv`):
  the order that leaves the least weight on edges pointing up (a minimum
  feedback arc set, `graphs.condensed_order`), and each module's layer
  once those edges are set aside (OZONE's layering, Laval et al. 2012).
- The items that point up (`upward_items.tsv`): the items at the ends of
  the pairs those upward edges carry, chosen greedily, each the one that
  ends the most pairs not yet ended, with the share of the upward pairs
  covered so far. Greedy covering is within a factor ln(pairs) of the
  fewest items. The way to cut each is from Lakos's catalogue (1996,
  chapter 5): an item that names up is moved up or handed what it needs
  (escalation, a callback); an item named from below is moved down
  (demotion); a pair inside one type asks to split it (factoring).
- Item components, and the edges that hold each together
  (`item_components.tsv`, `item_unravel.tsv`): the shared edge (the one
  in the most cycles of the cover) is removed, the components found
  again, and again, until none holds more than half the items: OZONE's
  choice of edge, kept up until the component falls apart. A component
  that falls apart after two or three edges is held by those calls; what
  is left are the recursions. Whether a holding edge is the recursion of
  the problem (checking calls inference) or an incidental call is read
  from the edge: the table names it.

Cost: the components and cuts of `graphs.py` on each crate's graphs; the
cover is O(n (n + e)) for each component.
"""

import collections

import facts
import graphs
import measures

TYPE_KINDS = {"struct", "enum", "union"}
METHOD_KINDS = {"method", "impl_method"}


class Types:
    """The type each item is a part of, and the types whose methods are
    written in more than one module."""

    def __init__(self, base):
        self.base = base
        self.root = {}
        modules_of = collections.defaultdict(set)
        methods = collections.Counter()
        for key, item in base.items.items():
            top = base.lineage(key)[-1]
            if base.items[top][3] in TYPE_KINDS:
                self.root[key] = top
                if item[3] in METHOD_KINDS:
                    modules_of[top].add(item[5])
                    methods[top] += 1
        self.methods = methods
        self.method_modules = modules_of
        self.spread = {key for key, modules in modules_of.items()
                       if len(modules | {base.items[key][5]}) > 1}

    def cause(self, owner, target):
        left = self.root.get(owner)
        right = self.root.get(target)
        if left is not None and left == right:
            return "one type"
        if left in self.spread or right in self.spread:
            return "through a type"
        return "separate"


def module_weights(pairs_by_edge, keep):
    weights = {}
    for edge, pairs in pairs_by_edge.items():
        count = sum(1 for pair in pairs if keep(pair))
        if count:
            weights[edge] = count
    return weights


def cyclic_part(nodes, weights):
    """The modules in cycles, and the least cut of those cycles."""
    successors = collections.defaultdict(list)
    for source, target in weights:
        successors[source].append(target)
    in_cycles = 0
    total = 0
    exact = True
    bound = 0
    for component in graphs.components(sorted(nodes), successors):
        if len(component) < 2:
            continue
        members = set(component)
        inner = {edge: weight for edge, weight in weights.items()
                 if edge[0] in members and edge[1] in members}
        result = graphs.cut(sorted(component), inner)
        in_cycles += len(component)
        total += result.total
        bound += result.bound
        exact = exact and result.exact
    return in_cycles, total, exact, bound


def name(module):
    return module or "(root)"


def module_causes(base, types, modules, folder):
    cause_rows = []
    shared_rows = []
    for unit in sorted(modules):
        pairs_by_edge = modules[unit]
        weights = {edge: len(pairs) for edge, pairs in pairs_by_edge.items()}
        successors = collections.defaultdict(list)
        for source, target in weights:
            successors[source].append(target)
        nodes = sorted({node for edge in weights for node in edge})
        found = sorted((sorted(component) for component in graphs.components(nodes, successors)
                        if len(component) > 1), key=lambda component: (-len(component), component))
        for number, component in enumerate(found, start=1):
            members = set(component)
            inner_pairs = {edge: pairs for edge, pairs in pairs_by_edge.items()
                           if edge[0] in members and edge[1] in members}
            by_cause = collections.Counter()
            edge_cause = {}
            for edge, pairs in inner_pairs.items():
                counted = collections.Counter(types.cause(owner, target) for owner, target in pairs)
                by_cause.update(counted)
                edge_cause[edge] = counted
            total = sum(by_cause.values())
            without_type = module_weights(
                inner_pairs, lambda pair: types.cause(*pair) != "one type")
            separate = module_weights(
                inner_pairs, lambda pair: types.cause(*pair) == "separate")
            whole_cut = graphs.cut(component, {edge: len(pairs) for edge, pairs in inner_pairs.items()})
            after_type = cyclic_part(component, without_type)
            after_both = cyclic_part(component, separate)
            cause_rows.append([
                unit, number, len(component), total, by_cause["one type"], by_cause["through a type"],
                by_cause["separate"], whole_cut.total, "exact" if whole_cut.exact else "heuristic",
                after_type[0], after_type[1], "exact" if after_type[2] else "heuristic",
                after_both[0], after_both[1], "exact" if after_both[2] else "heuristic"])
            cover = graphs.shortest_cycle_cover(component, inner_pairs)
            through = collections.Counter()
            for cycle in cover:
                for edge in graphs.cycle_edges(cycle):
                    through[edge] += 1
            in_cut = {(edge[0], edge[1]) for edge in whole_cut.edges}
            ranked = sorted(through.items(), key=lambda entry: (-entry[1], len(inner_pairs[entry[0]]),
                                                                 entry[0]))
            for (source, target), count in ranked[:15]:
                counted = edge_cause[(source, target)]
                shared_rows.append([
                    unit, number, len(cover), name(source), name(target), count,
                    len(inner_pairs[(source, target)]), counted["one type"], counted["through a type"],
                    counted["separate"], "yes" if (source, target) in in_cut else ""])
    exactness = (base.names_exact + " A pair is a distinct (item, item named) that crosses modules, as "
                 "in `module_cycles.tsv`. Cuts are exact where the column says so: below "
                 f"{graphs.EXACT_NODES} modules by the program over subsets, above by Baharev et al.'s "
                 "lazy covers when they end within their budget.")
    measures.write_table(
        folder, "cycle_causes.tsv",
        "What holds each module cycle: its pairs by cause (`one type`: both ends parts of one struct, "
        "enum or union; `through a type`: one end a part of a type whose methods sit in several "
        "modules; `separate`: the rest), its least cut, and the modules left in cycles with their cut "
        "once the `one type` pairs, then those and the `through a type` pairs, are set aside", exactness,
        ["unit", "component", "modules", "pairs", "one_type", "through_a_type", "separate", "cut",
         "cut_is", "modules_without_one_type", "cut_without_one_type", "is",
         "modules_only_separate", "cut_only_separate", "is"], cause_rows, base.commit)
    measures.write_table(
        folder, "shared_edges.tsv",
        "The edges of each module cycle that the most cycles share: the cover of the component by a "
        "shortest cycle through each edge (Falleri et al. 2011), how many of its cycles pass through "
        "the edge, the edge's pairs by cause, and whether the least cut takes it; 15 a component",
        exactness + " The cover is one choice of shortest cycles: another choice can shift a count "
        "between edges of equal length.",
        ["unit", "component", "cover_cycles", "from", "to", "cycles_through", "pairs", "one_type",
         "through_a_type", "separate", "in_cut"], shared_rows, base.commit)
    return cause_rows, shared_rows


def spread_types(base, types, modules, folder):
    crossing = collections.Counter()
    for unit, pairs_by_edge in modules.items():
        for pairs in pairs_by_edge.values():
            for owner, target in pairs:
                if types.cause(owner, target) == "one type":
                    crossing[types.root[owner]] += 1
    rows = []
    for key in types.spread:
        item = base.items[key]
        unit = item[2]
        if base.units[unit][2] not in ("lib", "bin") or item[9]:
            continue
        spread_modules = sorted(types.method_modules[key] - {item[5]})
        rows.append([unit, item[8], name(item[5]), types.methods[key], len(types.method_modules[key]),
                     crossing[key], ",".join(name(module) for module in spread_modules[:12])
                     + (",…" if len(spread_modules) > 12 else "")])
    rows.sort(key=lambda row: (-row[5], -row[4], row[0], row[1]))
    measures.write_table(
        folder, "spread_types.tsv",
        "The structs, enums and unions whose methods are written in more than one module: their home "
        "module, methods, the modules the methods sit in, the pairs inside the type that cross modules, "
        "and the modules other than home (12 at most)", base.names_exact,
        ["unit", "type", "home", "methods", "method_modules", "crossing_pairs", "other_modules"],
        rows, base.commit)
    return rows


def layers(base, types, modules, folder):
    layer_rows = []
    upward_rows = []
    summary = []
    for unit in sorted(modules):
        unit_modules = {item[5] for item in base.items.values()
                        if item[2] == unit and not item[9] and item[3] != "module"}
        pairs_by_edge = modules[unit]
        weights = {edge: len(pairs) for edge, pairs in pairs_by_edge.items()}
        nodes = sorted(unit_modules | {node for edge in weights for node in edge})
        order, inexact, layer = graphs.condensed_order(nodes, weights)
        place = {node: index for index, node in enumerate(order)}
        up_out = collections.Counter()
        up_in = collections.Counter()
        upward_pairs = []
        for (source, target), pairs in pairs_by_edge.items():
            if place[source] > place[target]:
                up_out[source] += len(pairs)
                up_in[target] += len(pairs)
                upward_pairs.extend((source, target, owner, item) for owner, item in pairs)
        total_up = len(upward_pairs)
        total_pairs = sum(weights.values())
        for node in order:
            layer_rows.append([unit, name(node), layer[node], up_out[node], up_in[node]])
        # Greedy cover of the upward pairs by their ends.
        ends = collections.defaultdict(set)
        for index, (source, target, owner, item) in enumerate(upward_pairs):
            ends[("names up", owner)].add(index)
            ends[("named from below", base.owners.owner(item))].add(index)
        covered = set()
        picked = 0
        marks = {}
        crate_items = sum(1 for item in base.items.values()
                          if item[2] == unit and not item[9] and item[3] in facts.BODY_KINDS | TYPE_KINDS)
        while len(covered) < total_up:
            role, key = max(ends, key=lambda end: (len(ends[end] - covered), end[1], end[0]))
            new = ends.pop((role, key)) - covered
            if not new:
                break
            covered |= new
            picked += 1
            share = round(100 * len(covered) / total_up, 1)
            for threshold in (50, 80, 100):
                if threshold not in marks and share >= threshold:
                    marks[threshold] = picked
            causes = collections.Counter(types.cause(upward_pairs[index][2], upward_pairs[index][3])
                                         for index in new)
            others = collections.Counter(
                name(upward_pairs[index][1] if role == "names up" else upward_pairs[index][0])
                for index in new)
            if causes["one type"] > len(new) / 2:
                way = "split the type or its state (factoring)"
            elif role == "names up":
                way = "move up, or hand it what it needs (escalation, callback)"
            else:
                way = "move down (demotion)"
            if picked <= 40:
                item = base.items.get(key)
                upward_rows.append([
                    unit, picked, base.display(key), name(item[5]) if item else "", role, len(new),
                    share, causes["one type"], causes["through a type"], causes["separate"], way,
                    ",".join(f"{module}:{count}" for module, count in sorted(
                        others.items(), key=lambda entry: (-entry[1], entry[0]))[:4])])
        summary.append([unit, len(nodes), max(layer.values()) + 1 if layer else 0, total_pairs, total_up,
                        "exact" if not inexact else "heuristic in " + ",".join(
                            str(len(component)) for component, _, _ in inexact),
                        marks.get(50, ""), marks.get(80, ""), marks.get(100, picked), crate_items])
    exactness = (base.names_exact + " The order is exact where `order_is` says so (each component's "
                 "least cut, by the program over subsets or Baharev et al.'s lazy covers). Another order of "
                 "the same upward weight can exist and give other layers.")
    measures.write_table(
        folder, "module_layers.tsv",
        "Each crate's modules in an order that leaves the least weight pointing up, top first: the "
        "module, its layer (0 has no edge down), and the pairs it sends up and receives from below",
        exactness, ["unit", "module", "layer", "pairs_up", "pairs_from_below"], layer_rows, base.commit)
    measures.write_table(
        folder, "upward_items.tsv",
        "The items at the ends of the pairs that point up in that order, picked greedily, each the end "
        "of the most pairs not yet ended (40 a crate): whether it names up or is named from below, the "
        "pairs it ends, the share of upward pairs ended so far, those pairs by cause, the way Lakos's "
        "catalogue cuts it, and the modules on the other side",
        exactness + " The greedy pick is within ln(pairs) of the fewest items.",
        ["unit", "rank", "item", "module", "role", "pairs", "covered_percent", "one_type",
         "through_a_type", "separate", "way", "other_modules"], upward_rows, base.commit)
    measures.write_table(
        folder, "layering.tsv",
        "For each crate: its modules, layers, pairs, pairs that point up in the least order, and the "
        "items the greedy pick needs to end half, 80% and all of them, beside the items of the crate "
        "(bodies and types)", exactness,
        ["unit", "modules", "layers", "pairs", "pairs_up", "order_is", "items_for_half",
         "items_for_80", "items_for_all", "crate_items"], summary, base.commit)
    return summary, upward_rows


def unravel(members, inner, steps):
    """Removes, one at a time, the edge the most cycles of the largest
    component left share, until that component holds at most half the
    members: each step's edge, its share of the cover, and the sizes
    left."""
    edges = dict(inner)
    result = []
    for _ in range(steps):
        successors = collections.defaultdict(list)
        for source, target in edges:
            successors[source].append(target)
        left = sorted((component for component in graphs.components(sorted(members), successors)
                       if len(component) > 1), key=len, reverse=True)
        if not left or 2 * len(left[0]) <= len(members):
            break
        largest = set(left[0])
        part = {edge: weight for edge, weight in edges.items()
                if edge[0] in largest and edge[1] in largest}
        cover = graphs.shortest_cycle_cover(sorted(largest), part)
        through = collections.Counter(edge for cycle in cover for edge in graphs.cycle_edges(cycle))
        edge = max(through, key=lambda each: (through[each], -part[each], each))
        weight = edges.pop(edge)
        successors = collections.defaultdict(list)
        for source, target in edges:
            successors[source].append(target)
        after = sorted((len(component) for component in graphs.components(sorted(members), successors)
                        if len(component) > 1), reverse=True)
        result.append((edge, weight, through[edge], len(cover), after))
    return result


UNRAVEL_SIZE = 10
UNRAVEL_STEPS = 10


def item_components(base, functions, folder):
    rows = []
    step_rows = []
    for unit in sorted(functions):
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
            result = graphs.cut(component, inner)
            steps = unravel(component, inner, UNRAVEL_STEPS) if len(component) >= UNRAVEL_SIZE else []
            for index, ((source, target), weight, through, cover, after) in enumerate(steps, start=1):
                step_rows.append([unit, number, index, base.display(source), base.display(target), weight,
                                  through, cover, ",".join(str(size) for size in after[:6])])
            halved = (len(steps) if steps and 2 * (steps[-1][4][0] if steps[-1][4] else 0)
                      <= len(component) else "")
            rows.append([
                unit, number, len(component), len(inner), result.total,
                "exact" if result.exact else "heuristic", result.bound, len(result.edges),
                halved if len(component) >= UNRAVEL_SIZE else "",
                ",".join(str(size) for size in steps[-1][4][:6]) if steps else "",
                ",".join(f"{module}:{count}" for module, count in collections.Counter(
                    name(base.items[node][5]) for node in component).most_common(6))])
    exactness = (base.names_exact + " Edges as in `function_cycles.tsv`. The cut is exact where the "
                 "column says so. The unravelling is greedy: each step takes the edge most cycles of a "
                 "cover share (Falleri et al.'s cover, CycleTable's shared edge, OZONE's choice), not "
                 "the fewest edges that halve the component.")
    measures.write_table(
        folder, "item_components.tsv",
        "Each item component: its least cut (places and edges), how many shared edges, removed one by "
        "one, leave no component of more than half its items (for components of "
        f"{UNRAVEL_SIZE} items or more), the sizes left then, and the modules it spans", exactness,
        ["unit", "component", "items", "edges", "cut", "cut_is", "lower_bound", "cut_edges",
         "edges_to_halve", "sizes_left", "modules"], rows, base.commit)
    measures.write_table(
        folder, "item_unravel.tsv",
        "The steps of that unravelling: the edge removed (caller, item named, places), the cycles of "
        "the cover through it and the cover's size, and the components of more than one item left",
        exactness, ["unit", "component", "step", "from", "to", "places", "cycles_through",
                    "cover_cycles", "sizes_left"], step_rows, base.commit)
    return rows, step_rows


def write(base, folder, modules, functions):
    types = Types(base)
    causes = module_causes(base, types, modules, folder)
    spread = spread_types(base, types, modules, folder)
    layering = layers(base, types, modules, folder)
    components = item_components(base, functions, folder)
    return causes, spread, layering, components
