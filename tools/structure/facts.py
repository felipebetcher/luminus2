"""The fact base: the compiler's account of every item and every name of
the workspace, rust-analyzer's index beside it, and Cargo's graph of
crates, in one SQLite file.

An item is known by its key, where its name is written:
`file:line:column`, the line from 1 and the column in bytes from 0. Both
sources give that place for a definition, so they join on it with no path
to compare. A module that is the scope of a name and no item is
`mod:<unit>|<path>`.

A unit is one crate of Rust: the library of a package with its test
build, its binary, or one of its integration tests. A view says whose
code a fact is: `source`, or `test` for a test build's own code (an item
under `cfg(test)`, an integration test).

Tables:

- `meta(key, value)`: the commit and the tools the facts come from, and
  `sources`, the digest of the files of the compiler they were read from
  (`sources_digest`).
- `packages(name, folder, workspace)`; `dependencies(package, dependency,
  kind)`: what each package declares, `normal`, `dev` or `build`.
- `units(unit, package, kind, root)`: a unit is named by its package for
  a library, and `<package>/<kind>:<target>` for another target.
- `items(key, package, unit, kind, parent, module, visibility, exported,
  path, test_only)`: every item. `exported` is 1 where another crate can
  name it. `test_only` is 1 for an item only a test build has.
- `names(view, owner, package, target, kind, how, sites, by_macro,
  first_site)`: an owner names a target, as the compiler resolved it.
  `how` is `path`, `method`, `field`, `use`, or `macro` for a macro
  called. A target outside the workspace has the key `-` and `package`
  its crate.
- `uses(view, owner, package, target, kind, how)`: what the MIR of an
  owner's bodies uses, written or not.
- `reexports(package, module, name, visibility, target, target_package,
  kind)`.
- `impls(impl, self_type, self_package, trait, trait_package)`: the type
  an impl is of and the trait it implements, `-` where none is an item of
  the workspace. The parent of an item of an impl is its impl,
  `impl@<place>`.
- `implements(item, trait_item, trait_package)`: an item of a trait impl
  and the item of the trait it implements.
- `writes(view, owner, package, target, how, sites, first_site)`: an
  owner's MIR assigns a field (`set`) or takes it by `&mut` (`lend`), or
  writes a field further in in place (`set_within`, `lend_within`).
  `sites` counts MIR statements.
- `derefs(type, type_package, target, target_package, mutable)`: a type
  that dereferences to another; `mutable` is 1 where it is `DerefMut`.
- `scip_definitions(key, symbol)`: where the index defines each symbol.
- `scip_names(view, owner, target, sites, first_site)`: the references
  of rust-analyzer's index, each given to the innermost item around it
  under the owner rule of the compiler's facts.

Cost: one pass over each source. A reference of the index finds its
owner by a binary search among the definitions of its file, sorted by
where they start, then a walk back past those that end before it.
"""

import bisect
import collections
import hashlib
import os
import sqlite3
import subprocess

SCHEMA = """
CREATE TABLE meta(key TEXT PRIMARY KEY, value TEXT);
CREATE TABLE packages(name TEXT PRIMARY KEY, folder TEXT, workspace INTEGER);
CREATE TABLE dependencies(package TEXT, dependency TEXT, kind TEXT);
CREATE TABLE units(unit TEXT PRIMARY KEY, package TEXT, kind TEXT, root TEXT);
CREATE TABLE items(key TEXT PRIMARY KEY, package TEXT, unit TEXT, kind TEXT,
    parent TEXT, module TEXT, visibility TEXT, exported INTEGER, path TEXT,
    test_only INTEGER);
CREATE TABLE names(view TEXT, owner TEXT, package TEXT, target TEXT,
    kind TEXT, how TEXT, sites INTEGER, by_macro INTEGER, first_site TEXT);
CREATE TABLE uses(view TEXT, owner TEXT, package TEXT, target TEXT,
    kind TEXT, how TEXT);
CREATE TABLE reexports(package TEXT, module TEXT, name TEXT,
    visibility TEXT, target TEXT, target_package TEXT, kind TEXT);
CREATE TABLE impls(impl TEXT PRIMARY KEY, self_type TEXT, self_package TEXT,
    trait TEXT, trait_package TEXT);
CREATE TABLE writes(view TEXT, owner TEXT, package TEXT, target TEXT,
    how TEXT, sites INTEGER, first_site TEXT);
CREATE TABLE derefs(type TEXT, type_package TEXT, target TEXT,
    target_package TEXT, mutable INTEGER);
CREATE TABLE scip_definitions(key TEXT, symbol TEXT);
CREATE TABLE implements(item TEXT, trait_item TEXT, trait_package TEXT);
CREATE TABLE scip_names(view TEXT, owner TEXT, target TEXT, sites INTEGER,
    first_site TEXT);
"""

# The kinds whose code is a body: an item nested in one is part of it.
BODY_KINDS = {
    "function", "method", "trait_method", "impl_method", "constant",
    "static", "assoc_constant", "trait_assoc_constant", "impl_assoc_constant",
}
# The kinds owned by the type they are part of.
PART_KINDS = {"field", "variant"}


class Workspace:
    """Cargo's account of the packages: their folders, targets and the
    dependencies each declares."""

    def __init__(self, metadata, compiler):
        self.packages = {}
        self.folder_package = {}
        self.dependencies = []
        self.library_package = {}
        self.target_by_root = {}
        for package in metadata["packages"]:
            name = package["name"]
            folder = os.path.relpath(os.path.dirname(package["manifest_path"]), compiler)
            self.packages[name] = folder
            self.folder_package[folder] = name
            for dependency in package["dependencies"]:
                kind = dependency["kind"] or "normal"
                crate = (dependency.get("rename") or dependency["name"]).replace("-", "_")
                self.dependencies.append((name, crate, kind))
            for target in package["targets"]:
                root = os.path.relpath(target["src_path"], compiler)
                kinds = target["kind"]
                kind = "lib" if "lib" in kinds or "rlib" in kinds else kinds[0]
                self.target_by_root[root] = (name, target["name"], kind)
                if kind == "lib":
                    self.library_package[target["name"]] = name

    def package_of_key(self, key):
        """The package whose folder holds the file of a key."""
        parts = key.split("/")
        for length in range(len(parts) - 1, 0, -1):
            folder = "/".join(parts[:length])
            if folder in self.folder_package:
                return self.folder_package[folder]
        return None

    def package_of_crate(self, crate, key):
        if key != "-":
            return self.package_of_key(key) or crate
        return self.library_package.get(crate, crate)


def unit_name(package, target_name, kind):
    if kind == "lib":
        return package
    return f"{package}/{kind}:{target_name}"


def read_compiler_facts(folder, workspace):
    """Reads the files the driver wrote, one for each target compiled.
    A test build repeats its library: what an owner of the library writes
    is kept once, from the library, and the test build adds the owners it
    alone has."""
    builds = []
    for file_name in sorted(os.listdir(folder)):
        if not file_name.endswith(".tsv"):
            continue
        with open(os.path.join(folder, file_name), encoding="utf-8") as handle:
            lines = handle.read().split("\n")
        header = lines[0].split("\t")
        root = header[3]
        package, target_name, cargo_kind = workspace.target_by_root[root]
        harness = header[2] == "test"
        builds.append((package, target_name, cargo_kind, harness, lines))
    # A library's build without the harness first, so that its items and
    # owners are known when its test build is read.
    builds.sort(key=lambda build: (build[0], build[1], build[3]))

    items = {}
    names = collections.defaultdict(lambda: [0, 0, None, None])
    uses = set()
    reexports = set()
    implements = set()
    impls = {}
    writes = collections.defaultdict(lambda: [0, None])
    derefs = {}
    mutable = set()
    units = {}
    source_owners = collections.defaultdict(set)
    for package, target_name, cargo_kind, harness, lines in builds:
        unit = unit_name(package, target_name, cargo_kind)
        units[unit] = (package, cargo_kind, lines[0].split("\t")[3])
        # An integration test is test code whole; a harness build of a
        # library or a binary adds to it the owners only the harness has.
        whole_test = cargo_kind not in ("lib", "bin")
        known = source_owners[unit]

        def owner_of(raw):
            if raw.startswith("mod:"):
                return f"mod:{unit}|{raw[4:]}"
            return raw

        def view_of(owner):
            if whole_test:
                return "test"
            if not harness:
                known.add(owner)
                return "source"
            return None if owner in known else "test"

        for line in lines[1:]:
            if not line:
                continue
            fields = line.split("\t")
            tag = fields[0]
            if tag == "def":
                key, kind, parent, module, visibility, exported, path = fields[1:8]
                test_only = 1 if (whole_test or harness) else 0
                if key in items:
                    continue
                items[key] = (key, package, unit, kind, parent, module, visibility,
                              int(exported), path, test_only)
                if not harness and not whole_test:
                    known.add(key)
            elif tag == "name":
                owner = owner_of(fields[1])
                view = view_of(owner)
                if view is None:
                    continue
                crate, target, kind, site, sites, by_macro, how = fields[2:9]
                target_package = workspace.package_of_crate(crate, target)
                entry = names[(view, owner, target_package, target, kind, how)]
                entry[0] += int(sites)
                entry[1] += int(by_macro)
                if entry[2] is None:
                    entry[2] = site
            elif tag == "use":
                owner = owner_of(fields[1])
                view = view_of(owner)
                if view is None:
                    continue
                crate, target, kind, how = fields[2:6]
                uses.add((view, owner, workspace.package_of_crate(crate, target), target, kind, how))
            elif tag == "write":
                owner = owner_of(fields[1])
                view = view_of(owner)
                if view is None:
                    continue
                crate, target, how, site, sites = fields[2:7]
                entry = writes[(view, owner, workspace.package_of_crate(crate, target), target, how)]
                entry[0] += int(sites)
                if entry[1] is None:
                    entry[1] = site
            elif tag == "deref":
                type_crate, type_key, target_crate, target = fields[1:5]
                derefs[type_key] = (type_key, workspace.package_of_crate(type_crate, type_key),
                                    target, workspace.package_of_crate(target_crate, target))
            elif tag == "deref_mut":
                mutable.add(fields[2])
            elif tag == "impl":
                key, type_crate, self_type, trait_crate, trait = fields[1:6]
                impls.setdefault(key, (key, self_type, workspace.package_of_crate(type_crate, self_type),
                                       trait, workspace.package_of_crate(trait_crate, trait)))
            elif tag == "implements":
                key, crate, trait_item = fields[1:4]
                implements.add((key, trait_item, workspace.package_of_crate(crate, trait_item)))
            elif tag == "reexport":
                module, name, visibility, crate, target, kind = fields[1:7]
                if harness or whole_test:
                    continue
                reexports.add((package, module, name, visibility, target,
                               workspace.package_of_crate(crate, target), kind))
    name_rows = [
        (view, owner, package, target, kind, how, entry[0], entry[1], entry[2])
        for (view, owner, package, target, kind, how), entry in names.items()
    ]
    write_rows = [key + tuple(entry) for key, entry in writes.items()]
    deref_rows = [row + (int(row[0] in mutable),) for row in derefs.values() if row[0] != "-"]
    return units, items, name_rows, uses, reexports, implements, impls, write_rows, deref_rows


# The wire format of protocol buffers, enough to read a SCIP index
# (github.com/sourcegraph/scip, scip.proto).

def _varint(data, index):
    result = 0
    shift = 0
    while True:
        byte = data[index]
        index += 1
        result |= (byte & 0x7F) << shift
        if byte < 0x80:
            return result, index
        shift += 7


def _fields(data, index, end):
    while index < end:
        key, index = _varint(data, index)
        number = key >> 3
        wire = key & 7
        if wire == 0:
            value, index = _varint(data, index)
            yield number, value
        elif wire == 2:
            length, index = _varint(data, index)
            yield number, (index, index + length)
            index += length
        elif wire == 5:
            yield number, None
            index += 4
        elif wire == 1:
            yield number, None
            index += 8
        else:
            raise ValueError(f"wire type {wire} in the index")


def _packed(data, span):
    values = []
    index, end = span
    while index < end:
        value, index = _varint(data, index)
        values.append(value)
    return values


def _range(values):
    """A SCIP range: [line, start, end] on one line, or [line, start,
    end line, end]."""
    if len(values) == 3:
        return values[0], values[1], values[0], values[2]
    return values[0], values[1], values[2], values[3]


def read_index(path):
    """The documents of a SCIP index: for each file, its definitions with
    the range each encloses, and its references."""
    with open(path, "rb") as handle:
        data = handle.read()
    documents = {}
    for number, value in _fields(data, 0, len(data)):
        if number != 2:
            continue
        relative_path = None
        definitions = []
        references = []
        for field, inner in _fields(data, *value):
            if field == 1:
                relative_path = data[inner[0]:inner[1]].decode("utf-8")
            elif field == 2:
                place = None
                symbol = None
                roles = 0
                enclosing = None
                for part, content in _fields(data, *inner):
                    if part == 1:
                        place = _range(_packed(data, content))
                    elif part == 2:
                        symbol = data[content[0]:content[1]].decode("utf-8")
                    elif part == 3:
                        roles = content
                    elif part == 7:
                        enclosing = _range(_packed(data, content))
                if symbol is None or symbol.startswith("local "):
                    continue
                if roles & 1:
                    definitions.append((symbol, place, enclosing or place))
                else:
                    references.append((symbol, place))
        documents[relative_path] = (definitions, references)
    return documents


class Owners:
    """The owner rule of the compiler's facts, over the items: a field or
    a variant is its type's, an item nested in a body is the outermost
    body's."""

    def __init__(self, items):
        self.items = items

    def owner(self, key):
        chosen = key
        current = key
        while True:
            parent = self.items[current][4]
            if parent not in self.items:
                break
            kind = self.items[parent][3]
            if kind == "module":
                break
            if kind in BODY_KINDS:
                chosen = parent
            current = parent
        while self.items[chosen][3] in PART_KINDS:
            parent = self.items[chosen][4]
            if parent not in self.items:
                break
            chosen = parent
        return chosen


def scip_names(documents, items):
    """The references of the index as names: each given to the innermost
    item that encloses it, under the owner rule, and resolved to the item
    whose definition its symbol has, the one in its own unit first."""
    owners = Owners(items)
    unit_of_file = {}
    module_of_file = {}
    test_modules = set()
    for key, item in items.items():
        file = key.rsplit(":", 2)[0]
        unit_of_file.setdefault(file, item[2])
        module = item[5]
        if file not in module_of_file or len(module) < len(module_of_file[file]):
            module_of_file[file] = module
        if item[3] == "module" and item[9] == 1:
            name = item[8].rsplit("::", 1)[-1]
            test_modules.add(f"mod:{item[2]}|{module + '::' + name if module else name}")
    definitions_of_symbol = collections.defaultdict(list)
    for file, (definitions, _) in documents.items():
        for symbol, place, _ in definitions:
            key = f"{file}:{place[0] + 1}:{place[1]}"
            if key in items:
                definitions_of_symbol[symbol].append(key)
    matched = sum(len(keys) for keys in definitions_of_symbol.values())

    rows = collections.defaultdict(lambda: [0, None])
    unresolved = 0
    for file, (definitions, references) in documents.items():
        unit = unit_of_file.get(file)
        if unit is None:
            continue
        whole_test = "/" in unit and not unit.split("/", 1)[1].startswith("bin:")
        extents = []
        for symbol, place, enclosing in definitions:
            key = f"{file}:{place[0] + 1}:{place[1]}"
            if key in items:
                extents.append(((enclosing[0], enclosing[1]), (enclosing[2], enclosing[3]), key))
        extents.sort()
        starts = [extent[0] for extent in extents]
        file_module = f"mod:{unit}|{module_of_file.get(file, '')}"
        for symbol, place in references:
            candidates = definitions_of_symbol.get(symbol)
            if not candidates:
                unresolved += 1
                continue
            target = next((key for key in candidates if items[key][2] == unit), None)
            if target is None:
                target = next((key for key in candidates if items[key][2] == items[key][1]), candidates[0])
            # The innermost extent around the reference: extents nest, so
            # it is the one that starts last among those that hold it.
            position = (place[0], place[1])
            owner = file_module
            index = bisect.bisect_right(starts, position) - 1
            while index >= 0:
                start, end, key = extents[index]
                if position < end:
                    owner = owners.owner(key)
                    if items[owner][3] == "module":
                        name = items[owner][8].rsplit("::", 1)[-1]
                        module = items[owner][5]
                        owner = f"mod:{unit}|{module + '::' + name if module else name}"
                    break
                index -= 1
            test = whole_test or owner in test_modules or (owner in items and items[owner][9] == 1)
            view = "test" if test else "source"
            entry = rows[(view, owner, target)]
            entry[0] += 1
            if entry[1] is None:
                entry[1] = f"{file}:{place[0] + 1}:{place[1]}"
    result = [(view, owner, target, entry[0], entry[1]) for (view, owner, target), entry in rows.items()]
    return result, matched, unresolved


def sources_digest(compiler):
    """A digest of every file of the compiler git sees, tracked or not and
    not ignored, by its path and its bytes: two trees with one digest gave
    the same facts. O(the bytes of the files)."""
    listed = subprocess.run(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
                            cwd=compiler, check=True, capture_output=True).stdout
    digest = hashlib.blake2b(digest_size=16)
    for path in sorted(set(listed.split(b"\0")) - {b""}):
        full = os.path.join(compiler, os.fsdecode(path))
        if not os.path.isfile(full):
            continue
        digest.update(path + b"\0")
        with open(full, "rb") as handle:
            digest.update(hashlib.blake2b(handle.read(), digest_size=16).digest())
    return digest.hexdigest()


def build(database_path, metadata, compiler, facts_folder, index_path, meta):
    workspace = Workspace(metadata, compiler)
    (units, items, names, uses, reexports, implements, impls, writes,
     derefs) = read_compiler_facts(facts_folder, workspace)
    documents = read_index(index_path)
    scip_rows, matched, unresolved = scip_names(documents, items)
    meta = dict(meta)
    meta["scip_definitions_matched"] = str(matched)
    meta["scip_references_unresolved"] = str(unresolved)

    if os.path.exists(database_path):
        os.remove(database_path)
    connection = sqlite3.connect(database_path)
    connection.executescript(SCHEMA)
    connection.executemany("INSERT INTO meta VALUES (?, ?)", sorted(meta.items()))
    connection.executemany(
        "INSERT INTO packages VALUES (?, ?, 1)",
        sorted(workspace.packages.items()))
    externals = {crate for _, crate, _ in workspace.dependencies} - set(workspace.library_package)
    connection.executemany("INSERT INTO packages VALUES (?, NULL, 0)", sorted((crate,) for crate in externals))
    connection.executemany("INSERT INTO dependencies VALUES (?, ?, ?)", [
        (package, workspace.library_package.get(crate, crate), kind)
        for package, crate, kind in workspace.dependencies
    ])
    connection.executemany("INSERT INTO units VALUES (?, ?, ?, ?)",
                           [(unit,) + value for unit, value in sorted(units.items())])
    connection.executemany("INSERT INTO items VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)", items.values())
    connection.executemany("INSERT INTO names VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)", names)
    connection.executemany("INSERT INTO uses VALUES (?, ?, ?, ?, ?, ?)", sorted(uses))
    connection.executemany("INSERT INTO reexports VALUES (?, ?, ?, ?, ?, ?, ?)", sorted(reexports))
    connection.executemany("INSERT INTO impls VALUES (?, ?, ?, ?, ?)", sorted(impls.values()))
    connection.executemany("INSERT INTO writes VALUES (?, ?, ?, ?, ?, ?, ?)", sorted(writes))
    connection.executemany("INSERT INTO derefs VALUES (?, ?, ?, ?, ?)", sorted(derefs))
    connection.executemany("INSERT INTO scip_definitions VALUES (?, ?)", sorted(
        (f"{file}:{place[0] + 1}:{place[1]}", symbol)
        for file, (definitions, _) in documents.items() for symbol, place, _ in definitions))
    connection.executemany("INSERT INTO implements VALUES (?, ?, ?)", sorted(implements))
    connection.executemany("INSERT INTO scip_names VALUES (?, ?, ?, ?, ?)", scip_rows)
    connection.executescript("""
        CREATE INDEX names_owner ON names(owner);
        CREATE INDEX names_target ON names(target);
        CREATE INDEX uses_owner ON uses(owner);
        CREATE INDEX uses_target ON uses(target);
        CREATE INDEX scip_owner ON scip_names(owner);
    """)
    connection.commit()
    return connection
