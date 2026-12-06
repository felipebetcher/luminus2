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
"""

import collections

EXACT_NODES = 16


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


def cut(members, weights):
    """The edges to cut to break the cycles of a component, their weight,
    whether the cut is exact, and a lower bound on any cut."""
    inner = {edge: weight for edge, weight in weights.items() if edge[0] != edge[1]}
    if len(members) <= EXACT_NODES:
        order = exact_order(members, inner)
        exact = True
    else:
        order = heuristic_order(members, inner)
        exact = False
    place = {node: position for position, node in enumerate(order)}
    edges = sorted(((source, target, weight) for (source, target), weight in inner.items()
                    if place[source] > place[target]), key=lambda edge: (-edge[2], str(edge)))
    total = sum(edge[2] for edge in edges)
    bound = total if exact else packing_bound(members, inner)
    return edges, total, exact, bound
