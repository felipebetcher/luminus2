"""The graph algorithms of the measures: the strongly connected components
of a directed graph, and the cheapest edges to cut to break each one's
cycles (a minimum feedback arc set, by weight).

- Components: Tarjan's algorithm (1972), with its own stack in place of
  recursion. Time and space linear in nodes and edges.
- The cut of a component of at most `EXACT_NODES` nodes is exact: the
  dynamic program over subsets of nodes that places one node after a set
  and pays the weight of its edges into the set (as in Held and Karp's
  for orderings). Time O(2^n n), space O(2^n n).
- The cut of a larger one is a heuristic: the ordering of Eades, Lin and
  Smyth ("A fast and effective heuristic for the feedback arc set
  problem", 1993), weighted, then improved by sifting (Brandenburg and
  Hanauer, "Sifting algorithm for the feedback arc set problem", 2011):
  each node moves to the place in the order where the weight of the
  backward edges is least, until no move improves it. Time O(n + e) for
  the ordering and O(n (n + e)) for a round of sifting.
- Beside a heuristic cut, a lower bound on every cut: a packing of cycles,
  each found by a breadth-first search on the edges that still have
  weight, paid with its lightest edge's weight. Any cut pays at least the
  packing, so the gap between the two says how far from the least the cut
  can be. Time O(c (n + e)) for c cycles packed, at most e.
- An exact cut of a larger component where it can be had in budget:
  Baharev, Schichl, Neumaier and Achterberg, "An exact method for the
  minimum feedback arc set problem" (2021). The cut is a weighted set
  cover of the component's simple cycles; the cycles are added lazily, a
  shortest one through each edge of a heuristic cut of what the cover
  leaves cyclic, until the cover's arcs break every cycle. The cover is
  solved by `hitting_set`, a branch and bound written here (no integer
  programming solver is used). At its node budget it stops and the cut
  stays heuristic, with the best lower bound the covers proved: a limit
  only refuses.
- The cover of a component by short cycles (Falleri, Denier, Laval,
  Vismara and Ducasse, "Efficient retrieval and ranking of undesired
  package cycles", 2011): for each edge, one shortest cycle through it,
  by one breadth-first search from each node. At most e cycles; time
  O(n (n + e)). An edge in many of them is the "shared" edge of Laval,
  Denier and Ducasse's CycleTable (2009), whose removal breaks them all.
- Reach (the visibility matrix of MacCormack, Rusnak and Baldwin 2006):
  for each node, the set of nodes it reaches, itself included, as a bit
  set built over the components in reverse topological order. Time
  O(e n / w) and space O(n^2 / w) bits for words of w bits.
"""

import collections

EXACT_NODES = 16
# The nodes the branch and bound of one cover may open, and the covers the
# lazy loop may solve, before the cut is left heuristic.
COVER_NODES = 200000
COVER_ROUNDS = 60

Cut = collections.namedtuple("Cut", "order edges total exact bound")


def components(nodes, successors):
    """The strongly connected components, each a list of nodes."""
    index_of = {}
    low = {}
    on_stack = set()
    stack = []
    result = []
    counter = 0
    for root in nodes:
        if root in index_of:
            continue
        work = [(root, iter(successors.get(root, ())))]
        index_of[root] = low[root] = counter
        counter += 1
        stack.append(root)
        on_stack.add(root)
        while work:
            node, children = work[-1]
            advanced = False
            for child in children:
                if child not in index_of:
                    index_of[child] = low[child] = counter
                    counter += 1
                    stack.append(child)
                    on_stack.add(child)
                    work.append((child, iter(successors.get(child, ()))))
                    advanced = True
                    break
                if child in on_stack:
                    low[node] = min(low[node], index_of[child])
            if advanced:
                continue
            work.pop()
            if work:
                parent = work[-1][0]
                low[parent] = min(low[parent], low[node])
            if low[node] == index_of[node]:
                component = []
                while True:
                    member = stack.pop()
                    on_stack.discard(member)
                    component.append(member)
                    if member == node:
                        break
                result.append(component)
    return result


def exact_order(members, weights):
    """The order of least backward weight, by the program over subsets."""
    count = len(members)
    position = {node: index for index, node in enumerate(members)}
    into = [[0] * count for _ in range(count)]
    for (source, target), weight in weights.items():
        into[position[source]][position[target]] += weight
    full = 1 << count
    # cost_into[v][S]: the weight of the edges from v into the set S.
    cost_into = []
    for node in range(count):
        table = [0] * full
        row = into[node]
        for subset in range(1, full):
            low_bit = subset & -subset
            table[subset] = table[subset ^ low_bit] + row[low_bit.bit_length() - 1]
        cost_into.append(table)
    best = [None] * full
    choice = [0] * full
    best[0] = 0
    for subset in range(full):
        base = best[subset]
        if base is None:
            continue
        for node in range(count):
            bit = 1 << node
            if subset & bit:
                continue
            value = base + cost_into[node][subset]
            grown = subset | bit
            if best[grown] is None or value < best[grown]:
                best[grown] = value
                choice[grown] = node
    order = []
    subset = full - 1
    while subset:
        node = choice[subset]
        order.append(members[node])
        subset ^= 1 << node
    order.reverse()
    return order


def heuristic_order(members, weights):
    """Eades, Lin and Smyth's ordering, weighted, then sifting."""
    out_edges = collections.defaultdict(dict)
    in_edges = collections.defaultdict(dict)
    for (source, target), weight in weights.items():
        out_edges[source][target] = weight
        in_edges[target][source] = weight
    remaining = set(members)
    out_weight = {node: sum(out_edges[node].values()) for node in members}
    in_weight = {node: sum(in_edges[node].values()) for node in members}
    out_degree = {node: len(out_edges[node]) for node in members}
    in_degree = {node: len(in_edges[node]) for node in members}
    front = []
    back = []

    def remove(node):
        remaining.discard(node)
        for target, weight in out_edges[node].items():
            if target in remaining:
                in_weight[target] -= weight
                in_degree[target] -= 1
        for source, weight in in_edges[node].items():
            if source in remaining:
                out_weight[source] -= weight
                out_degree[source] -= 1

    while remaining:
        changed = True
        while changed:
            changed = False
            for node in sorted(remaining, key=str):
                if node not in remaining:
                    continue
                if out_degree[node] == 0:
                    back.append(node)
                    remove(node)
                    changed = True
                elif in_degree[node] == 0:
                    front.append(node)
                    remove(node)
                    changed = True
        if not remaining:
            break
        node = max(sorted(remaining, key=str), key=lambda each: out_weight[each] - in_weight[each])
        front.append(node)
        remove(node)
    order = front + back[::-1]
    return sift(order, out_edges, in_edges)


def sift(order, out_edges, in_edges):
    """Moves each node to the place where the backward weight is least,
    in rounds, until a round improves nothing."""
    improved = True
    while improved:
        improved = False
        for node in list(order):
            place = {each: position for position, each in enumerate(order)}
            current = place[node]
            current_cost = sum(weight for source, weight in in_edges[node].items()
                               if source != node and place[source] > current)
            current_cost += sum(weight for target, weight in out_edges[node].items()
                                if target != node and place[target] < current)
            rest = order[:current] + order[current + 1:]
            # Placed first, every edge into the node is backward; passing a
            # node u turns the edge u -> node forward and node -> u
            # backward.
            cost = sum(weight for source, weight in in_edges[node].items() if source != node)
            best_cost = cost
            best_place = 0
            for position, other in enumerate(rest, start=1):
                cost += out_edges[node].get(other, 0) - in_edges[node].get(other, 0)
                if cost < best_cost:
                    best_cost = cost
                    best_place = position
            if best_cost < current_cost:
                rest.insert(best_place, node)
                order = rest
                improved = True
    return order


def packing_bound(members, weights):
    """A lower bound on every cut: cycles packed by breadth-first search,
    each paid with its lightest residual weight."""
    residual = dict(weights)
    out_edges = collections.defaultdict(list)
    for (source, target) in weights:
        if source != target:
            out_edges[source].append(target)
    bound = 0
    for root in members:
        while True:
            parent = {root: None}
            queue = collections.deque([root])
            closing = None
            while queue and closing is None:
                node = queue.popleft()
                for target in out_edges[node]:
                    if residual[(node, target)] <= 0:
                        continue
                    if target == root:
                        closing = node
                        break
                    if target not in parent:
                        parent[target] = node
                        queue.append(target)
            if closing is None:
                break
            edges = [(closing, root)]
            node = closing
            while parent[node] is not None:
                edges.append((parent[node], node))
                node = parent[node]
            paid = min(residual[edge] for edge in edges)
            for edge in edges:
                residual[edge] -= paid
            bound += paid
    return bound


def backward(order, inner):
    place = {node: position for position, node in enumerate(order)}
    return sorted(((source, target, weight) for (source, target), weight in inner.items()
                   if place[source] > place[target]), key=lambda edge: (-edge[2], str(edge)))


def cut(members, weights):
    """The order of a component that leaves the least weight on edges
    pointing back, those edges, their weight, whether that is exact, and
    a lower bound on any cut."""
    inner = {edge: weight for edge, weight in weights.items() if edge[0] != edge[1]}
    if len(members) <= EXACT_NODES:
        order = exact_order(members, inner)
        edges = backward(order, inner)
        total = sum(edge[2] for edge in edges)
        return Cut(order, edges, total, True, total)
    order = heuristic_order(members, inner)
    edges = backward(order, inner)
    total = sum(edge[2] for edge in edges)
    bound = packing_bound(members, inner)
    if bound == total:
        return Cut(order, edges, total, True, total)
    lazy = lazy_exact(members, inner, order, total)
    if lazy.exact:
        return lazy
    return Cut(order, edges, total, False, max(bound, lazy.bound))


def shortest_path(start, goal, out_edges, removed):
    """A shortest path from start to goal on the edges not removed."""
    parent = {start: None}
    queue = collections.deque([start])
    while queue:
        node = queue.popleft()
        if node == goal:
            path = []
            while node is not None:
                path.append(node)
                node = parent[node]
            return path[::-1]
        for target in out_edges[node]:
            if target not in parent and (node, target) not in removed:
                parent[target] = node
                queue.append(target)
    return None


def _cycles_through(cut_edges, out_edges, removed):
    """A shortest cycle through each edge, on the edges not removed but it."""
    rows = []
    for source, target in cut_edges:
        path = shortest_path(target, source, out_edges, removed)
        if path is not None:
            rows.append(frozenset(zip(path, path[1:])) | {(source, target)})
    return rows


def hitting_set(rows, weights, budget):
    """The least weight of edges that meets every row, by branch and
    bound, or None where the budget of nodes ran out; and the lower bound
    proved at the root (a packing paid from residual weights, a feasible
    point of the dual of the cover)."""
    # A fixed order of the rows, so that the search, and where the budget
    # stops it, are the same on every run.
    rows = sorted(rows, key=lambda row: (len(row), sorted(map(str, row))))
    best = [sum(weights[edge] for row in rows for edge in row) + 1, None]
    opened = [0]

    def packing(uncovered, banned):
        residual = {}
        total = 0
        for row in sorted(uncovered, key=len):
            allowed = [edge for edge in row if edge not in banned]
            if not allowed:
                return None
            paid = min(residual.get(edge, weights[edge]) for edge in allowed)
            if paid <= 0:
                continue
            for edge in allowed:
                residual[edge] = residual.get(edge, weights[edge]) - paid
            total += paid
        return total

    root = packing(rows, frozenset())

    class OutOfBudget(Exception):
        pass

    def search(chosen, cost, uncovered, banned):
        opened[0] += 1
        if opened[0] > budget:
            raise OutOfBudget
        if not uncovered:
            if cost < best[0]:
                best[0], best[1] = cost, chosen
            return
        bound = packing(uncovered, banned)
        if bound is None or cost + bound >= best[0]:
            return
        row = min(uncovered, key=lambda each: (len(each - banned), sorted(each)))
        options = sorted(row - banned, key=lambda edge: (weights[edge], str(edge)))
        excluded = set(banned)
        for edge in options:
            search(chosen | {edge}, cost + weights[edge],
                   [each for each in uncovered if edge not in each], frozenset(excluded))
            excluded.add(edge)

    try:
        search(frozenset(), 0, list(rows), frozenset())
    except OutOfBudget:
        return None, root
    return best[1], best[0]


def lazy_exact(members, inner, order, total):
    """Baharev et al.'s method: covers of a growing set of cycles until
    one's arcs leave the component acyclic, or its weight meets the best
    cut found. Exact where it ends in budget."""
    out_edges = collections.defaultdict(list)
    for source, target in inner:
        out_edges[source].append(target)
    for node in out_edges:
        out_edges[node].sort(key=str)
    best_order, best_total = order, total
    best_edges = backward(order, inner)
    rows = set(_cycles_through([(edge[0], edge[1]) for edge in best_edges], out_edges, set()))
    lower = 0
    for _ in range(COVER_ROUNDS):
        chosen, value = hitting_set(list(rows), inner, COVER_NODES)
        if chosen is None:
            return Cut(best_order, best_edges, best_total, False, max(lower, value))
        lower = max(lower, value)
        if lower >= best_total:
            return Cut(best_order, best_edges, best_total, True, best_total)
        rest = {edge: weight for edge, weight in inner.items() if edge not in chosen}
        successors = collections.defaultdict(list)
        for source, target in rest:
            successors[source].append(target)
        found = components(list(members), successors)
        cyclic = [component for component in found if len(component) > 1]
        if not cyclic:
            # The cover breaks every cycle: it is a cut, and the least.
            acyclic_order = [node for component in reversed(found) for node in component]
            edges = backward(acyclic_order, inner)
            return Cut(acyclic_order, edges, sum(edge[2] for edge in edges), True, value)
        # A heuristic cut of what is left, joined to the cover, is a cut.
        more = []
        for component in cyclic:
            part = {edge: weight for edge, weight in rest.items()
                    if edge[0] in component and edge[1] in component}
            part_order = heuristic_order(component, part)
            more.extend((edge[0], edge[1]) for edge in backward(part_order, part))
        candidate = set(chosen) | set(more)
        candidate_total = sum(inner[edge] for edge in candidate)
        if candidate_total < best_total:
            kept = {edge: weight for edge, weight in inner.items() if edge not in candidate}
            successors = collections.defaultdict(list)
            for source, target in kept:
                successors[source].append(target)
            acyclic_order = [node for component in reversed(components(list(members), successors))
                             for node in component]
            best_order = acyclic_order
            best_edges = backward(acyclic_order, inner)
            best_total = sum(edge[2] for edge in best_edges)
        added = set(_cycles_through(more, out_edges, set(chosen))) - rows
        if not added:
            break
        rows |= added
    return Cut(best_order, best_edges, best_total, False, lower)


def shortest_cycle_cover(members, edges):
    """For each edge of a strongly connected component, one shortest
    cycle through it, as a tuple of nodes starting at the least; each
    cycle once."""
    member_set = set(members)
    out_edges = collections.defaultdict(list)
    in_edges = collections.defaultdict(list)
    for source, target in edges:
        if source != target and source in member_set and target in member_set:
            out_edges[source].append(target)
            in_edges[target].append(source)
    for node in out_edges:
        out_edges[node].sort(key=str)
    found = {}
    for root in sorted(member_set, key=str):
        # Each predecessor y of the root closes the cycle root .. y -> root.
        waiting = set(in_edges[root])
        parent = {root: None}
        queue = collections.deque([root])
        while queue and waiting:
            node = queue.popleft()
            for target in out_edges[node]:
                if target in parent:
                    continue
                parent[target] = node
                queue.append(target)
            if node in waiting:
                waiting.discard(node)
                path = []
                step = node
                while step is not None:
                    path.append(step)
                    step = parent[step]
                path.reverse()
                least = min(range(len(path)), key=lambda index: str(path[index]))
                cycle = tuple(path[least:] + path[:least])
                found.setdefault(cycle, None)
        if root in waiting:
            # A self-loop is no cycle here.
            waiting.discard(root)
    return list(found)


def cycle_edges(cycle):
    return [(cycle[index], cycle[(index + 1) % len(cycle)]) for index in range(len(cycle))]


def condensed_order(nodes, weights):
    """An order of all nodes, those that depend first, that leaves the
    least weight on edges pointing up (from a later node to an earlier),
    exact within each component the cut is exact for; the components it
    is not exact for; and the layer of each node: 0 for a node with no
    edge down, else one more than the highest layer below it once the
    edges pointing up are set aside."""
    successors = collections.defaultdict(list)
    for source, target in weights:
        if source != target:
            successors[source].append(target)
    found = components(sorted(nodes, key=str), successors)
    # Tarjan gives a component after every one it reaches: reversed, the
    # components that depend come first.
    order = []
    inexact = []
    for component in reversed(found):
        if len(component) == 1:
            order.extend(component)
            continue
        members = set(component)
        inner = {edge: weight for edge, weight in weights.items()
                 if edge[0] in members and edge[1] in members and edge[0] != edge[1]}
        result = cut(sorted(component, key=str), inner)
        order.extend(result.order)
        if not result.exact:
            inexact.append((sorted(component, key=str), result.total, result.bound))
    place = {node: index for index, node in enumerate(order)}
    layer = {}
    for node in reversed(order):
        below = [layer[target] for target in successors.get(node, ())
                 if place[target] > place[node]]
        layer[node] = 1 + max(below) if below else 0
    return order, inexact, layer


def reach(nodes, successors):
    """For each node, the number of nodes it reaches, itself included."""
    index = {node: position for position, node in enumerate(nodes)}
    found = components(nodes, successors)
    component_of = {}
    for number, component in enumerate(found):
        for node in component:
            component_of[node] = number
    masks = [0] * len(found)
    counts = [0] * len(found)
    for number, component in enumerate(found):
        mask = 0
        for node in component:
            mask |= 1 << index[node]
        for node in component:
            for target in successors.get(node, ()):
                other = component_of[target]
                if other != number:
                    mask |= masks[other]
        masks[number] = mask
        counts[number] = bin(mask).count("1")
    return {node: counts[component_of[node]] for node in nodes}, found
