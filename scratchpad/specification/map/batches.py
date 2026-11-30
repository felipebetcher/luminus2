#!/usr/bin/env python3
"""Divides the rules not read case by case into batches, by map.json.

Rules of one section stay together. Sections are joined while the batch
stays under a size of text, the two joined being those that share most:
the modules of the compiler tied to their rules, and the links their texts
make to each other. Each batch is then given a rank of how likely its
rules are to diverge, from what the map holds and nothing else.

Writes audit/<n>.input.json for each batch and prints the table.
Run from the root of the repository, after build.py.
Time: O(sections squared) per join; there are under a hundred sections.
"""

import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LINES = int(sys.argv[1]) if len(sys.argv) > 1 else 460

data = json.load(open(os.path.join(HERE, "map.json")))
rules = data["rules"]


def modules(rule):
    return set(rule["modules_citing"]) | set(rule["modules_of_rules_md"])


def section_of(anchor):
    return anchor.split("/")[0]


# Rules a program checked by `luminus check` cannot show: the backend, which
# does not exist yet (compilation.md), and what the project is for and
# trusts (README.md). They are no batch; they are listed apart.
NO_VERDICT_OF_CHECK = ("compilation.md", "README.md")

groups = {}
apart = []
for anchor, rule in rules.items():
    if rule["read_case_by_case"]:
        continue
    if rule["file"] in NO_VERDICT_OF_CHECK:
        apart.append(anchor)
        continue
    group = groups.setdefault(section_of(anchor), {"sections": [section_of(anchor)], "rules": [], "lines": 0, "modules": set(), "links": set()})
    group["rules"].append(anchor)
    group["lines"] += rule["lines"]
    group["modules"] |= modules(rule)
    group["links"] |= set(rule["links_to_sections"])

batches = list(groups.values())


def shared(a, b):
    union = a["modules"] | b["modules"]
    overlap = len(a["modules"] & b["modules"]) / len(union) if union else 0.0
    linked = len(a["links"] & set(b["sections"])) + len(b["links"] & set(a["sections"]))
    same_file = 0.15 if a["sections"][0].split("#")[0] == b["sections"][0].split("#")[0] else 0.0
    return overlap + 0.2 * min(linked, 3) + same_file


while True:
    best = None
    for i in range(len(batches)):
        for j in range(i + 1, len(batches)):
            if batches[i]["lines"] + batches[j]["lines"] > LINES:
                continue
            score = shared(batches[i], batches[j])
            if best is None or score > best[0]:
                best = (score, i, j)
    if best is None:
        break
    _, i, j = best
    a, b = batches[i], batches.pop(j)
    a["sections"] += b["sections"]
    a["rules"] += b["rules"]
    a["lines"] += b["lines"]
    a["modules"] |= b["modules"]
    a["links"] |= b["links"]


def risk(batch):
    """Higher where the map says a divergence is likelier: text per program
    that names the rule, rules decided in the checker in several modules,
    and codes the text names."""
    total = 0.0
    for anchor in batch["rules"]:
        rule = rules[anchor]
        checker = [m for m in modules(rule) if m.startswith("luminus_checker")]
        total += rule["lines"] / (1 + len(rule["programs"]))
        total += 2.0 * max(0, len(checker) - 1)
        total += 1.0 * len(rule["codes"])
    return total / max(1, batch["lines"])


order = list(data["rules"])
batches.sort(key=risk, reverse=True)
for number, batch in enumerate(batches, 1):
    batch["rules"].sort(key=order.index)
    rows = []
    for anchor in batch["rules"]:
        rule = rules[anchor]
        rows.append({
            "rule": anchor,
            "text": f"language/{rule['file']}:{rule['first_line']}-{rule['last_line']}",
            "lines": rule["lines"],
            "programs_that_name_it": rule["programs"],
            "links_to": rule["links_to_sections"],
            "modules_of_the_compiler": sorted(modules(rule)),
        })
    name = f"batch-{number:02d}"
    json.dump({"batch": name, "rules": rows}, open(os.path.join(HERE, "audit", f"{name}.input.json"), "w"), indent=1)
    crates = {}
    for module in batch["modules"]:
        crates[module.split("/")[0]] = crates.get(module.split("/")[0], 0) + 1
    top = ", ".join(f"{c.replace('luminus_', '')} {n}" for c, n in sorted(crates.items(), key=lambda item: -item[1])[:4])
    files = sorted({s.split("#")[0] for s in batch["sections"]})
    print(f"{name}: {len(batch['rules']):3d} rules, {batch['lines']:4d} lines, risk {risk(batch):.2f}; {', '.join(files)}; {top}")
    print("    " + ", ".join(s.split("#")[1] if "#" in s else s for s in batch["sections"]))
print(f"apart, no verdict of `check`: {len(apart)} rules of {', '.join(NO_VERDICT_OF_CHECK)}")
