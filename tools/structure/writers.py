"""Who writes each field (measure 7), and the scan of `state.md` beside it.

A function writes a field where its MIR assigns the field or takes it by
`&mut` or `&raw mut`: the last field of the place written (`set`, `lend`).
A call of a method that takes `&mut self` on the field borrows it so, and
counts; a write past a reference held in the field does not (it changes
what the field points at, not the field). A field further in, held by
value or in a `Box`, is written in place (`within`) and is counted apart.
The writer is the owner of the body (a closure is its function's). The
facts are the driver's (`write`), exact for the code compiled.

`state.md` (another session's text scan) gives, for the fields of the
structs of state, its count of writing functions and files. The table of
differences sets them beside the exact counts. Its scan counts `.f =`,
`&mut ….f`, `mem::replace`/`take`/`swap` and mutating methods of the
standard library on `.f`; it credits every struct with a field of that
name in scope (`twins`), does not follow `Deref`, and does not count a
method of the field's own type that takes `&mut self`. A difference is
read by those three.

Cost: one pass over the writes and one over `state.md`.
"""

import collections
import os
import re

import measures

DIRECT = {"set", "lend"}
WITHIN = {"set_within", "lend_within"}


def file_of(base, owner):
    if owner.startswith("mod:"):
        return None
    return owner.split(":", 1)[0]


def writers(base):
    """For each field: its writing owners by how."""
    result = collections.defaultdict(lambda: collections.defaultdict(set))
    sites = collections.Counter()
    for view, owner, package, target, how, count, first_site in base.writes:
        if view != "source" or target not in base.items:
            continue
        if base.items[target][3] != "field":
            continue
        result[target][how].add(owner)
        sites[(target, how)] += count
    return result, sites


def describe(base, owners):
    files = {file_of(base, owner) for owner in owners} - {None}
    modules = set()
    crates = set()
    for owner in owners:
        place = base.place(owner)
        if place is not None:
            modules.add(f"{place[1]}::{place[2]}" if place[2] else place[1])
            crates.add(place[0])
    return files, modules, crates


def parse_state(path):
    """The scanned writes of `state.md`: (struct, file hint, field) ->
    (functions, files) or a text where the cell is not a plain count."""
    found = {}
    if not os.path.exists(path):
        return found
    struct = None
    hint = None
    header = re.compile(r"^\*\*`(\w+)`\*\*(?: \(`([^`]+)`\))?")
    row = re.compile(r"^\| (`[^|]+) \| ([^|]+) \|")
    with open(path, encoding="utf-8") as handle:
        for line in handle:
            match = header.match(line)
            if match:
                struct, hint = match.group(1), match.group(2)
                inline = re.findall(r"`(\w+)` \((\d+)/(\d+)\)", line)
                for field, functions, files in inline:
                    found[(struct, hint, field)] = (int(functions), int(files))
                continue
            if line.startswith("## ") or line.startswith("### "):
                struct = hint = None
                continue
            match = row.match(line)
            if not match:
                continue
            first_cell = match.group(1)
            cell = match.group(2).strip()
            entries = []
            owner = None
            for braced_owner, braced in re.findall(r"`(\w+)::\{([^}]*)\}`", first_cell):
                entries.extend((braced_owner, None, field.strip()) for field in braced.split(","))
            first_cell = re.sub(r"`\w+::\{[^}]*\}`", "", first_cell)
            for each in re.findall(r"`([\w.:]+)`", first_cell):
                separator = "::" if "::" in each else "." if "." in each else None
                if separator:
                    owner, field = each.split(separator, 1)
                    if not re.fullmatch(r"\w+", field):
                        continue
                    entries.append((owner, None, field))
                elif owner is not None:
                    entries.append((owner, None, each))
                elif struct is not None:
                    entries.append((struct, hint, each))
            pieces = [piece.strip() for piece in cell.split(",")]
            whole = re.match(r"(\d+) fns / (\d+) files", cell)
            if whole and len(entries) == 1:
                found[entries[0]] = (int(whole.group(1)), int(whole.group(2)))
            elif len(pieces) == len(entries) and all(re.fullmatch(r"\d+/\d+|0", piece)
                                                     for piece in pieces):
                for entry, piece in zip(entries, pieces):
                    functions, _, files = piece.partition("/")
                    found[entry] = (int(functions), int(files or 0))
            elif re.match(r"0( |$)", cell):
                for entry in entries:
                    found[entry] = (0, 0)
            else:
                for entry in entries:
                    found.setdefault(entry, cell)
    return found


def taken(folder):
    path = os.path.join(folder, "state.md")
    if not os.path.exists(path):
        return "(no state.md)"
    with open(path, encoding="utf-8") as handle:
        match = re.search(r"Taken at `([0-9a-f]+)`", handle.read())
    return match.group(1) if match else "(no commit named)"


def resolve(base, fields_by_struct, struct, hint, field):
    """The field of the workspace a row of `state.md` means: the struct of
    that name that has the field, the file hint deciding between two."""
    candidates = [key for key in fields_by_struct.get((struct, field), ())]
    if hint:
        file_hint = hint.split(":", 1)[0]
        hinted = [key for key in candidates if key.split(":", 1)[0].endswith(file_hint)]
        if hinted:
            candidates = hinted
    return candidates


def write(base, folder):
    written, sites = writers(base)
    names = collections.Counter(item[8].rsplit("::", 1)[-1] for item in base.items.values()
                                if item[3] == "field" and not item[9])
    rows = []
    fields_by_struct = collections.defaultdict(list)
    for key, item in base.items.items():
        if item[3] != "field" or item[9]:
            continue
        parent = base.items.get(item[4])
        if parent is None:
            continue
        unit = item[2]
        if base.units[unit][2] not in ("lib", "bin"):
            continue
        field_name = item[8].rsplit("::", 1)[-1]
        fields_by_struct[(parent[8].rsplit("::", 1)[-1], field_name)].append(key)
        hows = written.get(key, {})
        direct = set().union(*(hows.get(how, set()) for how in DIRECT))
        within = set().union(*(hows.get(how, set()) for how in WITHIN)) - direct
        files, modules, crates = describe(base, direct)
        rows.append([item[1], parent[8], field_name, item[6], len(direct), len(hows.get("set", ())),
                     len(hows.get("lend", ())), len(files), len(modules), len(crates), len(within),
                     names[field_name] - 1,
                     ",".join(sorted(modules)[:8]) + (",…" if len(modules) > 8 else "")])
    rows.sort(key=lambda row: (-row[9], -row[8], -row[4], row[0], row[1], row[2]))
    exactness = (base.names_exact + " A write is the MIR's: an assignment of the field, or a `&mut` or "
                 "`&raw mut` borrow of it (a call of a method taking `&mut self` on it included), by "
                 "the owner of the body; a closure's write is its function's. `within`: functions that "
                 "write only a field inside it, in place.")
    measures.write_table(
        folder, "field_writers.tsv",
        "Who writes each field of each struct and enum variant of the libraries and binaries: the "
        "functions that assign it or borrow it mutably (all, those that assign, those that borrow), "
        "the files, modules and crates they are in, the functions that write only inside it, the "
        "other fields of the same name in the workspace (a text scan's twins), and the modules",
        exactness, ["package", "struct", "field", "visibility", "functions", "set", "lend", "files",
                    "modules", "crates", "within_only", "same_name", "writing_modules"],
        rows, base.commit)

    state = parse_state(os.path.join(folder, "state.md"))
    by_key = {}
    for row in rows:
        by_key[(row[1], row[2])] = row
    difference_rows = []
    for (struct, hint, field), scanned in sorted(state.items(), key=lambda entry: (entry[0][0], entry[0][2])):
        candidates = resolve(base, fields_by_struct, struct, hint, field)
        if len(candidates) != 1:
            difference_rows.append([struct, field, hint or "", scanned if isinstance(scanned, str)
                                    else f"{scanned[0]}/{scanned[1]}", "", "", "", "",
                                    f"{len(candidates)} fields of the workspace match"])
            continue
        key = candidates[0]
        hows = written.get(key, {})
        direct = set().union(*(hows.get(how, set()) for how in DIRECT))
        within = set().union(*(hows.get(how, set()) for how in WITHIN)) - direct
        files, modules, crates = describe(base, direct)
        exact = (len(direct), len(files))
        scanned_text = scanned if isinstance(scanned, str) else f"{scanned[0]}/{scanned[1]}"
        twins = names[field] - 1
        if isinstance(scanned, str):
            verdict = "not a count"
        elif scanned == exact:
            verdict = "same"
        elif scanned[0] > exact[0] and scanned[0] <= exact[0] + len(within):
            verdict = "scan higher: it counts writes of a field inside this one (`within` here)"
        elif scanned[0] > exact[0]:
            verdict = (f"scan higher: {twins} other fields named `{field}`" if twins
                       else "scan higher: cause not found")
        elif len(hows.get("set", ())) <= scanned[0]:
            verdict = "exact higher, in borrows: `&mut` taken for a method or through `Deref`"
        else:
            verdict = "exact higher, in assignments"
        difference_rows.append([struct, field, base.items[key][1], scanned_text, f"{exact[0]}/{exact[1]}",
                                len(hows.get("set", ())), len(hows.get("lend", ())), len(within), verdict])
    measures.write_table(
        folder, "field_writers_against_state.tsv",
        "The writes `state.md` scanned (functions/files) beside the exact ones, field by field, with "
        "the exact functions that assign, that borrow, and that write only a field inside it, and what "
        "the difference comes from",
        exactness + f" `state.md` says it was taken at {taken(folder)}.",
        ["struct", "field", "package_or_hint", "state_md", "exact", "exact_set", "exact_lend",
         "exact_within_only", "reading"],
        difference_rows, base.commit)
    return rows, difference_rows
