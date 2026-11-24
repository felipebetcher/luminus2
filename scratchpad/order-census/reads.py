#!/usr/bin/env python3
"""Tables of the census of reads through holes (`luminus_structures`,
`census.rs`), from the files the net of the measure wrote.

    python3 -I scratchpad/order-census/reads.py DIRECTORY [PHASE]

A line of a file is kind, phase, rule, place, outcome and count. With
PHASE, only the reads of that phase are counted (`core, the engine's
order`, `core, an order drawn`, `admit`).
"""

import collections
import os
import sys

# An answer that later changed: the read met a hole not yet told, which
# was told later in the same run, or read a lead a second value met later.
LATER = {"a hole, told later", "not identical, a hole at a head told later",
         "a lead, a second value later"}


def short(rule):
    """A rule by the last parts of its type."""
    rule = rule.replace("luminus_rules::listing::Performed<", "perform ").rstrip(">")
    return "::".join(part for part in rule.split("::")[-2:])


def main():
    directory = sys.argv[1]
    phase_asked = sys.argv[2] if len(sys.argv) > 2 else None
    rows = []
    for name in os.listdir(directory):
        for line in open(os.path.join(directory, name)):
            kind, phase, rule, site, outcome, count = line.rstrip("\n").split("\t")
            if phase_asked and phase != phase_asked:
                continue
            site = site.split("/crates/")[-1]
            rows.append((kind, phase, rule, site, outcome, int(count)))
    total = sum(row[-1] for row in rows)
    print(f"reads: {total}\n")
    print("| phase | reads | answer later changed |\n|---|---|---|")
    by_phase, later_phase = collections.Counter(), collections.Counter()
    for kind, phase, rule, site, outcome, count in rows:
        by_phase[phase] += count
        if outcome in LATER:
            later_phase[phase] += count
    for phase, count in by_phase.most_common():
        print(f"| {phase} | {count} | {later_phase[phase]} |")
    print("\n| kind | outcome | reads |\n|---|---|---|")
    by_outcome = collections.Counter()
    for kind, phase, rule, site, outcome, count in rows:
        by_outcome[(kind, outcome)] += count
    for (kind, outcome), count in sorted(by_outcome.items()):
        print(f"| {kind} | {outcome} | {count} |")
    later = [row for row in rows if row[4] in LATER]
    print(f"\nanswers that later changed: {sum(row[-1] for row in later)}")
    by_rule = collections.Counter()
    for kind, phase, rule, site, outcome, count in later:
        by_rule[short(rule)] += count
    print("\n| rule | answers that later changed |\n|---|---|")
    for rule, count in by_rule.most_common(30):
        print(f"| {rule} | {count} |")
    by_site = collections.Counter()
    kinds = collections.defaultdict(collections.Counter)
    for kind, phase, rule, site, outcome, count in later:
        by_site[site] += count
        kinds[site][kind] += count
    print("\n| place | kind | answers that later changed |\n|---|---|---|")
    for site, count in by_site.most_common(40):
        print(f"| {site} | {', '.join(kinds[site])} | {count} |")
    sites_all = {row[3] for row in rows if row[0] == "as it stands"}
    sites_later = {row[3] for row in later if row[0] == "as it stands"}
    print(f"\nplaces of `node_as_it_stands` that read: {len(sites_all)}; "
          f"whose answer later changed at least once: {len(sites_later)}")


if __name__ == "__main__":
    main()
