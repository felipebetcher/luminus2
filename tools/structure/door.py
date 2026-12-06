"""The door of each layer as it really is (measure 8).

A value of a type that dereferences (`Deref`) to another lends it every
method and field of the type it reaches: `a.m()` finds `m` on the target,
and on the target's target, down the chain. So a crate that holds a value
of an upper layer can call every `pub` method of each layer below it,
whatever its own dependencies and whatever a facade re-exports: the path
of the type need not be nameable, only the method `pub`.

For each crate, each type it defines is followed down its chain of
`Deref` (the driver's `deref` facts; a target the impl leaves as the
type's parameter is the parameter's default). For each type reached in
another crate, the table counts:

- `callable`: the methods of the type's inherent impls declared `pub`;
- `reexported_by`: the crates that re-export the layer's type (a facade
  such as `luminus_rules`), beside its own;
- `called`: of those, the ones the crate's code names or its MIR calls;
- the same for the type's `pub` fields: reachable, and named.

`door_methods.tsv` lists, for the layers reached from more than one
crate, each callable method and the crates that call it. A trait's
methods reach through `Deref` too where the trait is in scope; they are
the trait's door, not the layer's, and are not counted.

Cost: one walk of each chain, and one pass over the names and uses.
"""

import collections

import measures

TYPE_KINDS = {"struct", "enum", "union"}


def chains(base):
    """For each type, the types its chain of `Deref` reaches, with the
    depth and whether every step is `DerefMut`."""
    target = {}
    mutable = {}
    for type_key, _, target_key, _, is_mutable in base.derefs:
        if type_key in base.items and target_key in base.items:
            target[type_key] = target_key
            mutable[type_key] = bool(is_mutable)
    reached = {}
    for start in target:
        seen = []
        node = start
        all_mutable = True
        while node in target and target[node] not in seen and target[node] != start:
            all_mutable = all_mutable and mutable[node]
            node = target[node]
            seen.append(node)
            reached.setdefault(start, []).append((node, len(seen), all_mutable))
    return reached


def write(base, folder):
    reached = chains(base)
    methods = collections.defaultdict(list)
    fields = collections.defaultdict(list)
    for key, item in base.items.items():
        if item[9]:
            continue
        if item[3] == "method":
            whole = base.whole(key)
            if whole is not None and item[6] == "pub":
                methods[whole].append(key)
        elif item[3] == "field" and item[6] == "pub":
            fields[item[4]].append(key)
    named = collections.defaultdict(set)
    for view, owner, package, target, kind, how, _, _, _ in base.names:
        if view != "source":
            continue
        place = base.place(owner)
        if place is not None:
            named[place[0]].add(target)
    for view, owner, package, target, kind, how in base.uses:
        if view == "source" and how in ("function", "field"):
            place = base.place(owner)
            if place is not None:
                named[place[0]].add(target)
    rows = []
    callers = collections.defaultdict(set)
    layers_reached = collections.defaultdict(set)
    for start, chain in sorted(reached.items()):
        start_item = base.items[start]
        if start_item[9] or base.units[start_item[2]][2] not in ("lib", "bin"):
            continue
        package = start_item[1]
        declared = base.declared_for(package, "source")
        for layer, depth, all_mutable in chain:
            layer_item = base.items[layer]
            if layer_item[1] == package:
                continue
            callable_methods = methods.get(layer, [])
            called = [key for key in callable_methods if key in named[package]]
            for key in called:
                callers[key].add(package)
            layers_reached[layer].add(package)
            layer_fields = fields.get(layer, [])
            rows.append([
                package, start_item[8], layer_item[1], layer_item[8], depth,
                "yes" if all_mutable else "no", "yes" if layer_item[1] in declared else "no",
                ",".join(sorted(base.reexporters.get(layer, ()))) or "-", len(callable_methods), len(called),
                round(100 * len(called) / len(callable_methods), 1) if callable_methods else "",
                len(layer_fields), sum(1 for key in layer_fields if key in named[package])])
    exactness = (base.names_exact + " `callable` counts the `pub` methods of the type's inherent impls, "
                 "which a value reached by `Deref` lends whether or not its path can be named; "
                 "`called` counts those the crate's code names or its MIR calls.")
    measures.write_table(
        folder, "door.tsv",
        "The door of each layer as it really is: for each crate and each of its types, every type of "
        "another crate its chain of `Deref` reaches, at what depth, whether every step is `DerefMut`, "
        "whether the crate declares that crate, the crates that re-export the type, and the `pub` methods "
        "it can call there and those it calls, and the `pub` fields it reaches and names",
        exactness, ["package", "through", "layer_package", "layer", "depth", "mutable", "declared",
                    "reexported_by", "callable", "called", "called_percent", "pub_fields", "fields_named"],
        rows, base.commit)
    method_rows = []
    for layer, packages in sorted(layers_reached.items(), key=lambda entry: base.items[entry[0]][8]):
        if len(packages) < 2:
            continue
        for key in sorted(methods.get(layer, []), key=lambda each: base.items[each][8]):
            item = base.items[key]
            method_rows.append([item[1], base.items[layer][8], item[8].rsplit("::", 1)[-1], item[5],
                                "yes" if item[7] else "no", len(callers[key]),
                                ",".join(sorted(callers[key]))])
    measures.write_table(
        folder, "door_methods.tsv",
        "Each `pub` method of a layer that more than one crate reaches by `Deref`: its module, whether "
        "another crate can name it by a path, and the crates that reach it by `Deref` and call it",
        exactness, ["package", "layer", "method", "module", "exported", "calling_crates", "calling"],
        method_rows, base.commit)
    return rows, method_rows
