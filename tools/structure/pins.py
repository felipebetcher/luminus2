"""The pins: the measures an organising step brought down, or will, and
that a careless change can raise, each held at its count for each crate.
The counts of the tidy's marks are the ratchet of every commit
(`compiler/tidy/src/counts.rs`); these need the fact base, too heavy for
every commit, and are held when a phase closes.

Run, from the root of the repository, once `structure.py` has built the
fact base of the tree as it is:

    python3 tools/structure/structure.py
    python3 tools/structure/pins.py

It refuses a fact base not built from the files as they are, and each
measure that differs from its pin. A measure that went down is lowered
here; one that went up is raised here with its reason, in the same edit,
which a reviewer reads. A crate with no row is pinned at 0. With
`--print` it prints the rows as measured, to copy.

The measures, each counted per crate (a unit for the graphs: a library
or a binary):

- `unused_dependencies`: dependencies its code never names
  (`dependencies.tsv`, `unused`);
- `reexports_no_source_names`: names a facade re-exports that the source
  of no crate names, a test's at most (`facade_names.tsv`);
- `items_nobody_names`: items more visible than their module that
  nothing names, a module apart (`public_items.tsv`, `nobody`);
- `pub_items_only_own_crate`: `pub` items no other crate names, which
  could be private or `pub(crate)`, a `pub mod` no path names among them
  (`public_items.tsv`);
- `modules_in_cycles`: the modules in a cycle of modules of the crate
  (`module_cycles.tsv`);
- `item_knot`: the items of the largest cycle of items of the crate
  (`item_components.tsv`);
- `files_over_1500_lines`: the files of its sources longer than that.

Left out, because they move for honest reasons on most commits: the
cuts of the cycles, which weigh each pair of items a module adds; the
reach of a change (`reach.tsv`), which each new name moves; and the
crates' own cycles, which Cargo refuses.

Cost: reading the fact base, about 15 s and the 1.8 GB of `structure.py`
less its build; the components of each crate's graphs, O(nodes + edges);
no cut.
"""

import collections
import os
import sqlite3
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True

import facts  # noqa: E402
import measures  # noqa: E402

REPOSITORY = os.path.dirname(os.path.dirname(HERE))
COMPILER = os.path.join(REPOSITORY, "compiler")
DATABASE = os.path.join(COMPILER, "target", "structure", "facts.sqlite")
LONG_FILE = 1500

MEASURES = (
    "unused_dependencies",
    "reexports_no_source_names",
    "items_nobody_names",
    "pub_items_only_own_crate",
    "modules_in_cycles",
    "item_knot",
    "files_over_1500_lines",
)

# Each pin: the measure, the crate (or unit), the count held, and why it
# is not lower. A count of `None` holds nothing and says why.
PINS = [
    ("files_over_1500_lines", "luminus_checker_asking", 1,
     "not split yet; a file is split along its sections when its concern is organised"),
    ("files_over_1500_lines", "luminus_checker_report", 1,
     "not split yet; a file is split along its sections when its concern is organised"),
    ("files_over_1500_lines", "luminus_checker_tokens", 0,
     "the modules are in folders by concept, and `lib.rs` holds none"),
    ("files_over_1500_lines", "luminus_rules_conversion", 2,
     "not split yet; a file is split along its sections when its concern is organised"),
    ("files_over_1500_lines", "luminus_rules_use_count", 1,
     "not split yet; a file is split along its sections when its concern is organised"),
    ("files_over_1500_lines", "luminus_abstract_syntax", 1,
     "not split yet; a file is split along its sections when its concern is organised"),
    ("files_over_1500_lines", "luminus_rules", 1,
     "not split yet; a file is split along its sections when its concern is organised"),
    ("files_over_1500_lines", "luminus_syntax", 1,
     "not split yet; a file is split along its sections when its concern is organised"),
    ("files_over_1500_lines", "luminus_terms", 2,
     "not split yet; a file is split along its sections when its concern is organised"),
    ("files_over_1500_lines", "luminus_rules_typing", 5,
     "not split yet; a file is split along its sections when its concern is organised"),
    ("item_knot", "luminus_copies", 4,
     "a body calls copies and reads data symbols: a node names its callee, a copy, whose body is a "
     "node, and a data symbol, whose first value is a node"),
    ("item_knot", "luminus_backend", 7,
     "the leaves of a layout (`lower/laid.rs`): a record's fields, a variant's constructors and "
     "the parts of a held block are laid by the same reading, and each names the shape it holds"),
    ("item_knot", "luminus_checker", 287,
     "a cycle of items not cut yet; the organising steps cut the knots. A `match` checked against a "
     "binder not fixed yet waits for it (`matches.rs`, `match_checked`), a door of the walk. A press "
     "of the requests that wait takes up the walks they hold (`meeting.rs`, `pressed`), so each "
     "reading that presses, an end, a loop's call, a join point and a meeting's start, is in the "
     "walk's cycle. An end that waits on a part of a loop's head is taken up by the walk's dispatch "
     "and met again (`meeting.rs`, `left`). An end asks its value over the current value of each "
     "name its part writes (`writes.rs`, `asked_at_end`, by `current_local`, as `exit` reads them), "
     "and so does a meeting's end (`meeting.rs`, `value_asked`)"),
    ("item_knot", "luminus_checker_asking", 23,
     "a cycle of items not cut yet; the organising steps cut the knots. A press, or the end of a "
     "statement, keeps a part of a loop's head (`heads.rs`, `kept`), as the door does"),
    ("item_knot", "luminus_checker_goals", 3,
     "the door and the part: the part (`SearchKept`) holds the door (`DriverAbove`), whose "
     "functions take the view (`Searching`) that holds the part"),
    ("item_knot", "luminus_checker_propositions", 4,
     "the reading of a value in memory (`valid/reading.rs`, `value_here`): an array or a record "
     "is read element by element, each by the same reading"),
    ("item_knot", "luminus_checker_search", 7,
     "the search's own recursion, which is the theory's: the driver splits by cases and each "
     "branch is asked of the driver again (`driver.rs`, `proved_from`; `cases.rs`, `split`). A "
     "decider below asks it through the door (`goal.rs`, `DriverAbove`)"),
    ("item_knot", "luminus_checker_theories", 11,
     "the reading of decided equality (`equality/reading.rs`): a value's node is made of the nodes "
     "of its arguments, its fields and its indices, each read by the same interning"),
    ("item_knot", "luminus_checker_tokens", 17,
     "the search through its mends, which is the theory's recursion: a token found inside another, "
     "cut or mended to the request, is found again (`search.rs`, `find`, `chosen`; `moves/mend/`). "
     "The call driver and the driver of stages reach the search through the door (`view.rs`, "
     "`SearchAbove`)"),
    ("item_knot", "luminus_cli", 2, "a cycle of items not cut yet; the organising steps cut the knots"),
    ("item_knot", "luminus_rules_conversion", None,
     "the theory's own recursion (`luminus_rules_conversion/CLAUDE.md`): a rule added grows it, so it is "
     "measured and not held"),
    ("item_knot", "luminus_rules_layout", 6,
     "the theory's own recursion over a type: a record and a choice of constructors lay out each "
     "field's type (`layout.rs`, `laid`; `records.rs`). Conversion reaches the layout through "
     "`Externals` and names nothing of it"),
    ("item_knot", "luminus_rules_use_count", 2, "a cycle of items not cut yet; the organising steps cut the knots"),
    ("item_knot", "luminus_names", 6, "a cycle of items not cut yet; the organising steps cut the knots"),
    ("item_knot", "luminus_rules", 10, "a cycle of items not cut yet; the organising steps cut the knots"),
    ("item_knot", "luminus_terms", 2, "a cycle of items not cut yet; the organising steps cut the knots"),
    ("item_knot", "luminus_rules_typing", 39, "a cycle of items not cut yet; the organising steps cut the knots"),
    ("item_knot", "luminus_values", 23,
     "a recursive data type: the forms of a value (`ValueForm`, held by the struct `Value`) and "
     "the nodes that hold values (`value.rs`, `nodes/`), the proof of a cast among them "
     "(`CastProof`)"),
    ("item_knot", "luminus_rules_writer", 7, "a cycle of items not cut yet; the organising steps cut the knots"),
    ("items_nobody_names", "luminus_rules_layout", 1,
     "what the layout_nodes! macro writes for each call, which another call reads"),
    ("items_nobody_names", "luminus_structures", 2,
     "`is_empty` beside a public `len`, which clippy asks for"),
    ("items_nobody_names", "luminus_terms", 4, "`is_empty` beside a public `len`, which clippy asks for"),
    ("items_nobody_names", "luminus_values", 24,
     "what the enumeration! and constructors! macros write for each call, which another call reads; "
     "`MemoryOrder` and `UpdateOperation`, whose `NAMES` their roles read and whose numbers the "
     "backend reads once a call marks its keys"),
    ("modules_in_cycles", "luminus_checker", 76,
     "cycles of modules not cut yet; the move of the walk into folders by concept and the split "
     "of its long files put their modules in the cycle they were in"),
    ("modules_in_cycles", "luminus_checker_asking", 13,
     "cycles of modules not cut yet; the designs make the modules of a crate a DAG. The token that "
     "keeps the most (`heads/most.rs`) reads the live tokens through `unify.rs`, which reads the "
     "heads"),
    ("modules_in_cycles", "luminus_checker_report", 3,
     "cycles of modules not cut yet; the designs make the modules of a crate a DAG"),
    ("modules_in_cycles", "luminus_checker_goals", 4,
     "the part holds the door and the questions in work (`view.rs`, `goal.rs`, `in_work.rs`), "
     "whose signatures take the view, and a refutation names the splits of the goal (`answer.rs`)"),
    ("modules_in_cycles", "luminus_checker_propositions", 2,
     "`Valid` and the reading of a value in memory (`valid/`, `valid/reading.rs`), each asking the "
     "other of the parts of a value"),
    ("modules_in_cycles", "luminus_checker_search", 2,
     "the driver and cases (`driver.rs`, `cases.rs`): the search's own recursion"),
    ("modules_in_cycles", "luminus_checker_theories", 11,
     "every module of the theories: the closure of equality asks the arithmetic, the rules with a "
     "condition and the facts of tokens, and each of them reads equality's exchange of atoms "
     "(`equality/exchange.rs`) and the problem held (`held.rs`)"),
    ("modules_in_cycles", "luminus_checker_state", 10,
     "cycles of modules not cut yet; the designs make the modules of a crate a DAG"),
    ("modules_in_cycles", "luminus_checker_tokens", 28,
     "every module of the crate but `lib.rs`, which holds none: the 24 of before, with `lib.rs` now "
     "`call`, `search`, `contradiction`, `opened` and `stage`. Each module takes the view, whose "
     "door names the stages' types, and the waits write the moves they found (`waiting.rs`). Two "
     "crates would cut it (`verify-search.md`, part 7)"),
    ("modules_in_cycles", "luminus_cli", 3,
     "cycles of modules not cut yet; the designs make the modules of a crate a DAG"),
    ("modules_in_cycles", "luminus_rules_conversion", 57,
     "cycles of modules not cut yet; the designs make the modules of a crate a DAG. "
     "The part conversion keeps (`kept.rs`) is a module of its own, so that its fields are "
     "private to it, and it holds the state of the modules that read it through the view. "
     "The stack of the machine (`comparison/stack.rs`) left `machine.rs`, and stands in the "
     "cycle the machine was in: a rest holds the machine's turn. A step of weak head is a "
     "module of its own (`reduction/known.rs` among them), in the cycle of `spine.rs`, which "
     "runs the steps, as each step reads weak head; the lanes of a vector (`reduction/lanes.rs`) "
     "left `equation.rs` along its section, and stand in its cycle"),
    ("modules_in_cycles", "luminus_rules_layout", 2,
     "the theory's own recursion over a type: a record lays out each field's type (`records.rs`) "
     "by the walk of `layout.rs`, which lays out a record by `records.rs`"),
    ("modules_in_cycles", "luminus_rules_use_count", 26,
     "cycles of modules not cut yet; the designs make the modules of a crate a DAG. The search's "
     "index is held in the count beside the log it reads (`CountKept::paths`), and `paths` is the "
     "reading the replay and the index share, so both stand in the cycle of the log and its layer. "
     "The split of `log.rs` put its five files (`log/`) in the cycle it was in: they are its "
     "methods, which read the fields of what the count keeps"),
    ("modules_in_cycles", "luminus_names", 3,
     "cycles of modules not cut yet; the designs make the modules of a crate a DAG"),
    ("modules_in_cycles", "luminus_abstract_syntax", 4,
     "cycles of modules not cut yet; the designs make the modules of a crate a DAG"),
    ("modules_in_cycles", "luminus_rules", 13,
     "cycles of modules not cut yet; the designs make the modules of a crate a DAG. The splits of "
     "`copies.rs` and of its walk, the last the values the checker computed (`copies/computed.rs`), "
     "put the files that walk (`copies/`) in the cycle it was in: "
     "they are methods of `Check`, which the end of a block calls; the fields and the primitives "
     "are functions over a view, out of it"),
    ("modules_in_cycles", "luminus_terms", 13,
     "cycles of modules not cut yet; the split of form.rs put its modules in the cycle it was in"),
    ("modules_in_cycles", "luminus_tidy", 4,
     "cycles of modules not cut yet; the designs make the modules of a crate a DAG"),
    ("modules_in_cycles", "luminus_rules_typing", 43,
     "cycles of modules not cut yet; the move of typing into folders by concept and the split of "
     "its long files put their modules in the cycle they were in, and the shared reads of the "
     "parts of work (`kernel::reads`) name the shapes of `shape.rs`, whose rules read the view"),
    ("modules_in_cycles", "luminus_values", 20,
     "cycles of modules not cut yet; the split of value.rs and evaluate.rs put their modules in "
     "the cycle they were in. The parts of the region are modules of their own, so that their "
     "fields are private to them. The nodes hold values and a value's form names the handles of "
     "the nodes (`nodes` and `value`, a recursive data type), and the node of a refinement names "
     "the readings, which reach the region (`nodes`, `readings`, `region`). A repeat read by its "
     "count (`lists`) is a step of the machine that has the machine open what it waits for first, "
     "as an operation of numbers is (`numbers`)"),
    ("modules_in_cycles", "luminus_rules_block_in_work", 2,
     "cycles of modules not cut yet; the designs make the modules of a crate a DAG"),
    ("modules_in_cycles", "luminus_rules_writer", 2,
     "cycles of modules not cut yet; the designs make the modules of a crate a DAG"),
    ("pub_items_only_own_crate", "luminus_cache", 26,
     "the interface of a crate no crate uses yet, which its root re-exports"),
    ("pub_items_only_own_crate", "luminus_checker", 10,
     "fields the field_setting! macro of luminus_structures writes for each call"),
    ("pub_items_only_own_crate", "luminus_checker_asking", 2,
     "what rustc asks to be public: a type or a trait in the interface of a public item"),
    ("pub_items_only_own_crate", "luminus_checker_report", 2,
     "what rustc asks to be public: a type or a trait in the interface of a public item"),
    ("pub_items_only_own_crate", "luminus_checker_goals", 1,
     "what rustc asks to be public: `GivenUp`, in the public `Unproved`, which the crates above "
     "match without naming it"),
    ("pub_items_only_own_crate", "luminus_checker_state", 5,
     "what rustc asks to be public: `Point`, in the interface of the public trait `OnThePath`, "
     "and the mark of each part, the `Mark` of its `Part`"),
    ("pub_items_only_own_crate", "luminus_checker_tokens", 1,
     "what rustc asks to be public: a type or a trait in the interface of a public item"),
    ("pub_items_only_own_crate", "luminus_rules_conversion", 10,
     "what rustc asks to be public, a type or a trait in the interface of a public item, and "
     "two fields the field_setting! macro writes"),
    ("pub_items_only_own_crate", "luminus_rules_use_count", 1,
     "the field the field_setting! macro of luminus_structures writes for `CountPlace`"),
    ("pub_items_only_own_crate", "luminus_universe_levels", 3, "what rustc asks to be public: a type or a trait in the interface of a public item"),
    ("pub_items_only_own_crate", "luminus_structures", 1, "what rustc asks to be public: a type or a trait in the interface of a public item"),
    ("pub_items_only_own_crate", "luminus_syntax", 1, "what rustc asks to be public: a type or a trait in the interface of a public item"),
    ("pub_items_only_own_crate", "luminus_terms", 3, "what rustc asks to be public: a type or a trait in the interface of a public item"),
    ("pub_items_only_own_crate", "luminus_rules_typing", 13,
     "what rustc asks to be public, a type or a trait in the interface of a public item, and a "
     "field a checker crate's pattern of the whole tuple reads"),
    ("pub_items_only_own_crate", "luminus_values", 3,
     "what rustc asks to be public, a type or a trait in the interface of a public item, and a "
     "method the enumeration! macro writes"),
    ("pub_items_only_own_crate", "luminus_rules_block_in_work", 1,
     "what rustc asks to be public: `WorkKeptMark`, the mark of the public trait `Part` for `WorkKept`"),
    ("reexports_no_source_names", "luminus_rules", 5,
     "re-exports only tests name: the tunings the runner sets, `Certified` among them"),
]


def measured(base):
    """Each measure of each crate, as counted on the fact base and the
    files of the compiler."""
    counts = collections.Counter()
    for row in measures.dependencies(base, None):
        if row[8] == "unused":
            counts[("unused_dependencies", row[0])] += 1
    _, names = measures.facade(base, None)
    for row in names:
        if row[5] == 0:
            counts[("reexports_no_source_names", row[0])] += 1
    for row in measures.public_surface(base, None):
        package, kind, visibility, who, could_be = row[0], row[2], row[3], row[5], row[6]
        if who == "nobody" and kind != "module":
            counts[("items_nobody_names", package)] += 1
        elif visibility == "pub" and could_be in ("private", "pub(crate)"):
            counts[("pub_items_only_own_crate", package)] += 1
    modules, functions, _ = measures.crate_graphs(base)
    for unit, edges in modules.items():
        weights = {edge: len(pairs) for edge, pairs in edges.items()}
        in_cycles = sum(len(component) for component in measures.cyclic_components(weights))
        if in_cycles:
            counts[("modules_in_cycles", unit)] = in_cycles
    for unit, weights in functions.items():
        components = measures.cyclic_components(dict(weights))
        if components:
            counts[("item_knot", unit)] = len(components[0])
    crates = os.path.join(COMPILER, "crates")
    for crate in sorted(os.listdir(crates)):
        for folder, _, files in os.walk(os.path.join(crates, crate, "src")):
            for name in files:
                if not name.endswith(".rs"):
                    continue
                with open(os.path.join(folder, name), encoding="utf-8") as handle:
                    if sum(1 for _ in handle) > LONG_FILE:
                        counts[("files_over_1500_lines", crate)] += 1
    return counts


def refusals(counts):
    """What differs from the pins, and what is wrong with a pin."""
    found = []
    pinned = {}
    for measure, crate, count, why in PINS:
        if measure not in MEASURES:
            found.append(f"({measure!r}, {crate!r}): no measure of that name")
        if not why.strip():
            found.append(f"({measure!r}, {crate!r}): a pin says why it is not lower")
        if (measure, crate) in pinned:
            found.append(f"({measure!r}, {crate!r}): pinned twice")
        pinned[(measure, crate)] = count
    for key in sorted(set(counts) | set(pinned)):
        pin = pinned.get(key, 0)
        count = counts.get(key, 0)
        if pin is None or pin == count:
            continue
        if count > pin:
            found.append(f"({key[0]!r}, {key[1]!r}): {count}, above its pin {pin}: what raised it "
                         f"goes, or the pin is raised in `pins.py` with its reason")
        else:
            found.append(f"({key[0]!r}, {key[1]!r}): {count}, below its pin {pin}: lower the pin "
                         f"in `pins.py`")
    return found


def main():
    if not os.path.exists(DATABASE):
        raise SystemExit("no fact base: run `python3 tools/structure/structure.py` first")
    connection = sqlite3.connect(DATABASE)
    base = measures.Base(connection, COMPILER)
    connection.close()
    if base.meta.get("sources") != facts.sources_digest(COMPILER):
        raise SystemExit(f"the fact base is of {base.commit}, not of the files as they are: run "
                         "`python3 tools/structure/structure.py` first")
    counts = measured(base)
    if "--print" in sys.argv[1:]:
        for (measure, crate), count in sorted(counts.items()):
            print(f'    ("{measure}", "{crate}", {count}, ""),')
    found = refusals(counts)
    for refusal in found:
        print("pins:", refusal)
    held = sum(1 for _, _, count, _ in PINS if count is not None)
    print(f"the pins: {held} held, {len(found)} refused")
    if found:
        sys.exit(1)


if __name__ == "__main__":
    main()
