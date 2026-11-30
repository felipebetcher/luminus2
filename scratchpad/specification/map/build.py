#!/usr/bin/env python3
"""Builds map.json: the rules of language/ and what ties each to the rest.

Read from the repository, with no judgement of anyone's:

- the rules, as `luminus_cli/tests/coverage.rs` enumerates them (a section
  or a bold lead-in that says something), with the lines of each;
- the links a rule's text makes to other sections;
- the codes a rule's text names, and the table of codes of
  `luminus_diagnostics/src/code.rs`;
- the programs that name a rule (`//~ RULE`) and the codes each expects;
- the modules of the compiler tied to a rule, by three ways kept apart: a
  comment of the module cites the rule's section; the module reports a
  code the rule names; `scratchpad/health/rules.md` names the module in
  the rule's row;
- whether the rule was read case by case, from the batches of
  `scratchpad/specification/remaining.md`.

Run from the root of the repository: python3 scratchpad/specification/map/build.py
Time: O(the bytes of language/, tests/ and the sources of the compiler).
"""

import collections
import json
import os
import re
import subprocess
import sys

ROOT = os.getcwd()
LANGUAGE = os.path.join(ROOT, "language")
CRATES = os.path.join(ROOT, "compiler", "crates")
OUT = os.path.join(ROOT, "scratchpad", "specification", "map", "map.json")


def anchor_of(words):
    out = []
    for character in words.strip():
        if character == " ":
            out.append("-")
        elif character.isascii() and (character.islower() or character.isdigit() or character in "_-"):
            out.append(character)
        elif character.isascii() and character.isupper():
            out.append(character.lower())
    return "".join(out)


def lead_in(line):
    if line.startswith("- "):
        line = line[2:]
    if not line.startswith("**"):
        return None
    rest = line[2:]
    end = rest.find("**")
    if end < 0:
        return None
    words = rest[:end]
    return words[:-1] if words.endswith(".") else None


def read_language():
    """The rules in order, each with its file, its section and its lines."""
    rules = []
    for name in sorted(os.listdir(LANGUAGE)):
        if not name.endswith(".md"):
            continue
        lines = open(os.path.join(LANGUAGE, name), encoding="utf-8").read().split("\n")
        section = name
        references = False
        rule, start, said = name, 0, False
        fence = False
        for index, line in enumerate(lines):
            if fence:
                if line.lstrip().startswith("```"):
                    fence = False
                continue
            if line.lstrip().startswith("```"):
                fence, said = True, True
                continue
            heading = None
            if line.startswith("##"):
                heading = line[2:].lstrip("#")
            following = None
            if heading is not None:
                words = anchor_of(heading)
                section = f"{name}#{words}"
                following = (section, words == "references")
            else:
                words = lead_in(line)
                if words is not None:
                    following = (f"{section}/{anchor_of(words)}", references)
            if following is not None:
                anchor, under = following
                if said and not references:
                    rules.append((rule, name, start, index))
                rule, start = anchor, index
                references = under
                said = heading is None
                if heading is not None:
                    continue
            if line.startswith("# "):
                section = f"{name}#{anchor_of(line[2:])}"
                rule, start = section, index
                continue
            if line.strip():
                said = True
        if said and not references:
            rules.append((rule, name, start, len(lines)))
    out = collections.OrderedDict()
    for anchor, name, start, end in rules:
        lines = open(os.path.join(LANGUAGE, name), encoding="utf-8").read().split("\n")[start:end]
        out[anchor] = {"file": name, "first_line": start + 1, "last_line": end, "text": "\n".join(lines)}
    return out


def section_of(anchor):
    return anchor.split("/")[0]


LINK = re.compile(r"\]\(([a-zA-Z_]*\.md)?#([a-z0-9_-]+)\)")
CODE = re.compile(r"LUS(\d{4})")


def read_codes():
    """The table of codes: number -> name and the sections the table gives."""
    text = open(os.path.join(CRATES, "luminus_diagnostics", "src", "code.rs"), encoding="utf-8").read()
    table = {}
    row = re.compile(r"^\s+([A-Z][A-Za-z0-9]+) = (\d+), (Error|Warning), \"([^\"]*)\", \[([^\]]*)\];", re.M)
    for name, number, severity, title, rules in row.findall(text):
        table[f"LUS{int(number):04d}"] = {
            "name": name,
            "severity": severity,
            "title": title,
            "sections_of_the_table": re.findall(r"\"([^\"]+)\"", rules),
        }
    return table


def sources():
    for crate in sorted(os.listdir(CRATES)):
        folder = os.path.join(CRATES, crate, "src")
        for directory, _, files in os.walk(folder):
            for file in sorted(files):
                if file.endswith(".rs"):
                    path = os.path.join(directory, file)
                    yield os.path.relpath(path, CRATES).replace("/src/", "/", 1), path


def read_programs():
    """Each program file that carries a mark: the rules and the codes."""
    programs = {}
    for folder in ("tests", "examples", "library"):
        for directory, _, files in os.walk(os.path.join(ROOT, folder)):
            for file in sorted(files):
                if not file.endswith(".lus"):
                    continue
                path = os.path.join(directory, file)
                text = open(path, encoding="utf-8", errors="replace").read()
                rules = sorted(set(re.findall(r"//~ RULE (\S+)", text)))
                errors = re.findall(r"//~ (?:ERROR|WARNING) (LUS\d{4})", text)
                programs[os.path.relpath(path, ROOT)] = {
                    "rules": rules,
                    "codes_expected": sorted(set(errors)),
                    "refusals": len(errors),
                    "statements": len(re.findall(r"^\S.*?(=|:)", text, re.M)),
                }
    return programs


def rules_of_program_folder(programs):
    """A program names its rules in one file; the files beside it in the
    same folder of `tests/` exercise neighbouring rules. Kept apart."""
    return programs


def read_rules_md(rules):
    """The row of each rule in rules.md: the modules it names."""
    path = os.path.join(ROOT, "scratchpad", "health", "rules.md")
    if not os.path.exists(path):
        return {}
    named = collections.defaultdict(set)
    place = re.compile(r"`?([a-z_]+)/src/([a-z_/]+\.rs)")
    crates = set(os.listdir(CRATES))
    for line in open(path, encoding="utf-8"):
        if not line.startswith("| `"):
            continue
        cells = line.split("|")
        first = cells[1]
        anchors = []
        base = None
        for word in re.findall(r"`([^`]+)`", first):
            if ".md" in word:
                base = word
                anchors.append(word)
            elif base is not None:
                anchors.append(section_of(base) + "/" + word.lstrip("/"))
        modules = set()
        for crate, file in place.findall(line):
            full = crate if crate in crates else f"luminus_{crate}"
            if full in crates:
                modules.add(f"{full}/{file}")
        for anchor in anchors:
            if anchor in rules:
                named[anchor] |= modules
    return named


def read_batches(rules):
    """The rules remaining.md lists as not read case by case, by batch."""
    path = os.path.join(ROOT, "scratchpad", "specification", "remaining.md")
    not_read = {}
    if not os.path.exists(path):
        return not_read
    batch = None
    inside = False
    item = ""
    items = []
    for line in open(path, encoding="utf-8"):
        heading = re.match(r"### Batch (\d+)", line)
        if heading:
            batch = int(heading.group(1))
            continue
        if line.startswith("## "):
            inside = line.startswith("## The rules not read")
            batch = batch if inside else None
            continue
        if batch is None or not inside:
            continue
        if line.startswith("- "):
            if item:
                items.append((batch, item))
            item = line[2:].strip()
        elif line.startswith("  ") and item:
            item += " " + line.strip()
        elif not line.strip():
            if item:
                items.append((batch, item))
            item = ""
    if item:
        items.append((batch, item))
    for batch, item in items:
        base = None
        for word in re.split(r",\s*", item):
            word = word.strip().strip("`").strip()
            word = re.sub(r"\s*\(.*$", "", word)
            if not word:
                continue
            if ".md" in word:
                base = word
                anchor = word
            elif base is not None and word.startswith("/"):
                anchor = section_of(base) + word
            elif base is not None and word.startswith("#"):
                base = base.split("#")[0] + word
                anchor = base
            else:
                continue
            if anchor in rules:
                not_read[anchor] = batch
    return not_read


def main():
    rules = read_language()
    sections = collections.defaultdict(list)
    for anchor in rules:
        sections[section_of(anchor)].append(anchor)
    codes = read_codes()
    programs = read_programs()

    # Links and codes of each rule's text.
    for anchor, rule in rules.items():
        links = set()
        for file, target in LINK.findall(rule["text"]):
            links.add(f"{file or rule['file']}#{target}")
        links.discard(section_of(anchor))
        rule["links_to_sections"] = sorted(link for link in links if link in sections)
        rule["codes"] = sorted({f"LUS{number}" for number in CODE.findall(rule["text"])})
        rule["lines"] = len([line for line in rule["text"].split("\n") if line.strip()])
        rule["programs"] = []
        rule["modules_citing"] = []
        rule["modules_reporting_its_codes"] = []
        rule["modules_of_rules_md"] = []

    for path, program in programs.items():
        for name in program["rules"]:
            if name in rules:
                rules[name]["programs"].append(path)

    # Where a code is reported, and which module cites which section.
    name_of = {entry["name"]: code for code, entry in codes.items()}
    reported = collections.defaultdict(set)
    citing = collections.defaultdict(set)
    title_of = {}
    for anchor in rules:
        title_of.setdefault(anchor.split("#")[0], {})
    by_words = collections.defaultdict(dict)
    for anchor in rules:
        file = anchor.split("#")[0]
        last = anchor.split("#")[-1].split("/")[-1] if "#" in anchor else ""
        by_words[file].setdefault(last, []).append(anchor)
    mention = re.compile(r"`?([a-z]+\.md)`?(?:#([a-z0-9_/-]+)|,\s+((?:[A-Z`][^,;:.()\n]{1,60}?))(?=[,;:.()]|\s+(?:and|is|says|gives|asks)\b))")
    wildcard = {}
    for module, path in sources():
        text = open(path, encoding="utf-8", errors="replace").read()
        if module.startswith("luminus_diagnostics/"):
            continue
        for name in set(re.findall(r"Code::([A-Z][A-Za-z0-9]+)", text)):
            if name in name_of:
                reported[name_of[name]].add(module)
        flat = re.sub(r"\n\s*//[/!]?\s?", " ", text)
        for file, anchor, words in mention.findall(flat):
            targets = []
            if anchor:
                full = f"{file}#{anchor}"
                if full in rules:
                    targets = [full]
                elif full in sections:
                    targets = [full] if full in rules else sections[full][:1]
            elif words:
                key = anchor_of(words.strip("` "))
                targets = by_words.get(file, {}).get(key, [])
            for target in targets:
                citing[target].add(module)
        arms = len(re.findall(r"^\s*_ =>", text, re.M))
        if arms:
            wildcard[module] = arms

    from_rules_md = read_rules_md(rules)
    not_read = read_batches(rules)

    for anchor, rule in rules.items():
        rule["modules_citing"] = sorted(citing.get(anchor, ()))
        modules = set()
        for code in rule["codes"]:
            modules |= reported.get(code, set())
        rule["modules_reporting_its_codes"] = sorted(modules)
        rule["modules_of_rules_md"] = sorted(from_rules_md.get(anchor, ()))
        rule["read_case_by_case"] = anchor not in not_read
        rule["batch_of_remaining_md"] = not_read.get(anchor)
        del rule["text"]

    links_in = collections.defaultdict(set)
    for anchor, rule in rules.items():
        for target in rule["links_to_sections"]:
            links_in[target].add(section_of(anchor))
    section_rows = {}
    for section, members in sections.items():
        section_rows[section] = {
            "rules": members,
            "linked_from_sections": sorted(links_in.get(section, ())),
        }

    for code, entry in codes.items():
        entry["reported_in"] = sorted(reported.get(code, ()))
        entry["rules_naming_it"] = [anchor for anchor, rule in rules.items() if code in rule["codes"]]
        entry["programs_expecting_it"] = sum(1 for program in programs.values() if code in program["codes_expected"])

    commit = subprocess.run(["git", "rev-parse", "--short", "HEAD"], capture_output=True, text=True, cwd=ROOT).stdout.strip()
    data = {
        "commit": commit,
        "rules": rules,
        "sections": section_rows,
        "codes": codes,
        "programs": {path: program for path, program in programs.items() if program["rules"] or program["codes_expected"]},
        "catch_all_arms_by_module": wildcard,
    }
    with open(OUT, "w", encoding="utf-8") as file:
        json.dump(data, file, indent=1, sort_keys=False)
        file.write("\n")
    print(f"{len(rules)} rules in {len(sections)} sections; {sum(1 for r in rules.values() if not r['read_case_by_case'])} not read case by case; {len(codes)} codes; {len(programs)} program files", file=sys.stderr)


if __name__ == "__main__":
    main()
