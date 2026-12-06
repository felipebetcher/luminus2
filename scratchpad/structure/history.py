"""The counts of `history.md`, from its table of fixes and from git.

Run from the root of the repository: `python3 scratchpad/structure/history.py`.
It reads the rows of `history.md` under "The rows" (one per fix, read
by hand) and the commits of the window, and prints the totals by class
and by rule, the commits that wrote the lines each fix changed (SZZ,
Śliwerski, Zimmermann and Zeller, MSR 2005), the files where fixes
land, and the pairs of files that change together.
It changes nothing.
"""

import collections
import re
import subprocess

# The window: every commit after the last row of the old faults file.
START = "32d53532b"
END = "5720a014a"
# A commit that touches more source files than this is left out of the
# pairs: a rename or a sweep says nothing of what belongs together.
CAP = 10
# A pair is shown only where it changed together in this many commits,
# the least support of Zimmermann et al. (ICSE 2004) as Herzig and Zeller
# (MSR 2013) use it. Confidence is the share of the commits of the file
# that changes less in which the other changed too.
SUPPORT = 3
# A file is ranked by fixes per thousand lines only with this many fixes.
FIXES = 3

DEFINITION = re.compile(r"\bfn ([a-z_][a-z0-9_]{3,})\b")
SOURCE = re.compile(r"^compiler/crates/[a-z_]+/src/.*\.rs$")
# A line of a `use` or `mod` list: names, paths, braces and commas alone.
IMPORT = re.compile(r"^((pub(\([a-z]+\))? )?(use|mod) .*|[A-Za-z0-9_:{}, ]+|.* as [A-Za-z_]+,?)[,;]?$")
NO_DEFECT = {"library", "hardening"}


def git(*arguments):
    return subprocess.run(
        ["git", *arguments], check=True, capture_output=True
    ).stdout.decode(errors="replace")


def rows():
    table = []
    with open("scratchpad/structure/history.md") as text:
        reading = False
        for line in text:
            reading = reading or line.startswith("## The rows")
            if not reading or not line.startswith("| `"):
                continue
            cells = [cell.strip() for cell in line.strip().strip("|").split("|")]
            table.append(
                {
                    "hash": cells[0].strip("`"),
                    "class": cells[3],
                    "made": cells[5],
                    "rule": cells[6],
                    "tangled": cells[7],
                }
            )
    return table


def files_of(commit):
    return [
        path
        for path in git("show", "--format=", "--name-only", "--no-renames", commit).split()
        if SOURCE.match(path)
    ]


def changed_files(commit):
    """The source files where a commit changed code: a changed line that is
    no comment, no blank and no part of a `use` or `mod` list. A file whose
    only change is a re-exported name does not count as touched."""
    found = set()
    path = None
    for line in git("show", "--format=", "-U0", "--no-renames", commit, "--", "compiler/crates").splitlines():
        if line.startswith("+++ "):
            name = line[6:] if line.startswith("+++ b/") else None
            path = name if name and SOURCE.match(name) else None
        elif path and line[:1] in "+-" and not line.startswith(("+++", "---")):
            code = line[1:].strip()
            if code and not code.startswith("//") and not IMPORT.match(code):
                found.add(path)
    return sorted(found)


def lines_of(path):
    try:
        with open(path) as text:
            return sum(1 for _ in text)
    except FileNotFoundError:
        return 0


def short(path):
    return path.removeprefix("compiler/crates/").replace("/src/", "/")


def totals(table):
    print("## Fixes by class\n")
    for name, count in collections.Counter(row["class"] for row in table).most_common():
        print(f"{name}: {count}")
    print(f"\nall: {len(table)}")
    tangled = [row["hash"] for row in table if row["tangled"]]
    print(f"tangled (more than one defect): {len(tangled)}")
    print("\n## Fixes a rule's mechanism would have refused\n")
    by_rule = collections.Counter(
        re.match(r"\d+", row["rule"]).group() for row in table if row["rule"] != "—"
    )
    for rule in range(1, 35):
        if by_rule[str(rule)]:
            print(f"rule {rule}: {by_rule[str(rule)]}")
    print(f"no rule: {sum(1 for row in table if row['rule'] == '—')}")


def code_line(text):
    text = text.strip()
    return bool(text) and not text.startswith("//") and not IMPORT.match(text)


def lines_removed(commit):
    """For each source file, the lines of code a commit removed or
    changed, numbered as they stand in its parent."""
    removed = collections.defaultdict(list)
    path = None
    old = 0
    for line in git("diff", "-U0", "--no-renames", f"{commit}^", commit, "--", "compiler/crates").splitlines():
        if line.startswith("--- "):
            name = line[6:] if line.startswith("--- a/") else None
            path = name if name and SOURCE.match(name) else None
        elif line.startswith("+++ "):
            continue
        elif line.startswith("@@"):
            old = int(re.match(r"@@ -(\d+)", line).group(1))
        elif line.startswith("-"):
            if path and code_line(line[1:]):
                removed[path].append(old)
            old += 1
    return removed


def written_by(commit):
    """The commits that wrote the lines a fix removed or changed, read by
    `git blame` at the fix's parent, white space ignored (SZZ)."""
    found = collections.Counter()
    for path, numbers in lines_removed(commit).items():
        ranges = []
        for number in numbers:
            if ranges and ranges[-1][1] == number - 1:
                ranges[-1][1] = number
            else:
                ranges.append([number, number])
        arguments = [argument for low, high in ranges for argument in ("-L", f"{low},{high}")]
        blame = git("blame", "--porcelain", "-w", *arguments, f"{commit}^", "--", path)
        for line in blame.splitlines():
            match = re.match(r"^([0-9a-f]{40}) \d+ \d+", line)
            if match:
                found[match.group(1)] += 1
    return found


def day(commit):
    return int(git("log", "-1", "--format=%ct", commit))


def szz(table):
    window = git("rev-list", "--no-merges", f"{START}..{END}").split()
    in_window = set(window)
    subject = {
        commit: git("log", "-1", "--format=%s", commit) for commit in window
    }
    defects = [row for row in table if row["class"] not in NO_DEFECT | {"missing"}]
    fixes = {git("rev-parse", row["hash"]).strip() for row in table}
    blamed = 0
    inside = 0
    by_a_fix = 0
    ages = []
    inducing = set()
    named = []
    for row in defects:
        commit = git("rev-parse", row["hash"]).strip()
        found = written_by(commit)
        if not found:
            continue
        blamed += 1
        inducing.update(found)
        if any(written in in_window for written in found):
            inside += 1
        if any(written in fixes or subject.get(written, "").startswith("fix") for written in found):
            by_a_fix += 1
        most = found.most_common(1)[0][0]
        ages.append((day(commit) - day(most)) / 86400)
        hashes = re.findall(r"[0-9a-f]{9}", row["made"])
        for made in hashes:
            full = git("rev-parse", made).strip()
            named.append((row["hash"], made, full in found))
    ages.sort()
    print("\n## Where the lines a fix changed were written (SZZ)\n")
    print(f"defects of the compiler: {len(defects)}")
    print(f"fixes that changed or removed a line of code: {blamed}")
    print(f"fixes that only added lines, which SZZ cannot place: {len(defects) - blamed}")
    print(f"of the {blamed}, a line was written in the window: {inside}")
    print(f"of the {blamed}, a line was written by a fix: {by_a_fix}")
    if ages:
        print(f"days from the commit that wrote most of the lines to the fix: median {ages[len(ages) // 2]:.1f}")
    for fix, made, agrees in named:
        print(f"made by hand {made} for {fix}: {'among' if agrees else 'not among'} the commits SZZ names")
    source = [commit for commit in window if changed_files(commit)]
    induced = inducing & set(source)
    for name, group in (("fixes", [c for c in source if c in fixes]), ("other commits", [c for c in source if c not in fixes])):
        share = sum(1 for c in group if c in induced) / max(len(group), 1)
        print(f"{name} that wrote a line a later fix changed: {sum(1 for c in group if c in induced)} of {len(group)} ({100 * share:.0f}%)")


def landing(table):
    commits = git("rev-list", "--no-merges", f"{START}..{END}").split()
    touched = collections.Counter()
    for commit in commits:
        touched.update(set(files_of(commit)))
    fixed = collections.Counter()
    for row in table:
        if row["class"] not in NO_DEFECT:
            fixed.update(changed_files(row["hash"]))
    ranked = []
    for path, fixes in fixed.items():
        lines = lines_of(path)
        if fixes >= FIXES and lines:
            ranked.append((1000 * fixes / lines, path, fixes, lines, touched[path]))
    ranked.sort(reverse=True)
    print(f"\n## Fix commits per thousand lines (files with {FIXES} or more)\n")
    print("| file | fixes | lines | per 1000 | commits |")
    print("|---|---|---|---|---|")
    for rate, path, fixes, lines, all_commits in ranked[:20]:
        print(f"| `{short(path)}` | {fixes} | {lines} | {rate:.1f} | {all_commits} |")
    print(f"\ncommits in the window: {len(commits)}; files a fix touched: {len(fixed)}")
    crates = collections.defaultdict(lambda: [set(), set(), 0])
    for commit in commits:
        for path in files_of(commit):
            crates[short(path).split("/")[0]][1].add(commit)
    for row in table:
        if row["class"] not in NO_DEFECT:
            for path in changed_files(row["hash"]):
                crates[short(path).split("/")[0]][0].add(row["hash"])
    for path in git("ls-files", "compiler/crates").split():
        if SOURCE.match(path):
            crates[short(path).split("/")[0]][2] += lines_of(path)
    print("\n| crate | fixes | lines | per 1000 | commits |")
    print("|---|---|---|---|---|")
    by_rate = sorted(crates.items(), key=lambda item: -len(item[1][0]) / max(item[1][2], 1))
    for crate, (fixes, all_commits, lines) in by_rate:
        if fixes:
            rate = 1000 * len(fixes) / lines
            print(f"| `{crate}` | {len(fixes)} | {lines} | {rate:.2f} | {len(all_commits)} |")


def pairs():
    commits = git("rev-list", "--no-merges", f"{START}..{END}").split()
    changed = collections.Counter()
    together = collections.Counter()
    kept = 0
    for commit in commits:
        files = changed_files(commit)
        if not files or len(files) > CAP:
            continue
        kept += 1
        changed.update(files)
        for index, one in enumerate(files):
            for other in files[index + 1 :]:
                together[(one, other)] += 1
    found = []
    for (one, other), count in together.items():
        if count < SUPPORT:
            continue
        lift = count * kept / (changed[one] * changed[other])
        found.append((lift, count, one, other))
    found.sort(reverse=True)
    alone = defined_alone()
    print(f"\n## Pairs that change together (support {SUPPORT}, cap {CAP} files)\n")
    print(f"commits with 1 to {CAP} source files: {kept}")
    print("| one | other | together | one alone | other alone | lift | confidence | named |")
    print("|---|---|---|---|---|---|---|---|")
    for lift, count, one, other in found[:40]:
        confidence = count / min(changed[one], changed[other])
        print(
            f"| `{short(one)}` | `{short(other)}` | {count} | {changed[one]} "
            f"| {changed[other]} | {lift:.1f} | {100 * confidence:.0f}% | {named(one, other, alone)} |"
        )


def module_paths(path):
    """The paths by which another file names the module of `path`."""
    crate, _, inside = short(path).partition("/")
    parts = inside.removesuffix(".rs").split("/")
    if parts[-1] in ("lib", "mod"):
        parts = parts[:-1]
    module = "::".join(parts)
    names = [crate] if not module else [f"{crate}::{module}", f"crate::{module}"]
    if parts:
        names.append(f"super::{parts[-1]}")
    return crate, names


def defined_alone():
    """Each function name defined in one source file of the compiler alone."""
    where = collections.defaultdict(set)
    for path in git("ls-files", "compiler/crates").split():
        if SOURCE.match(path):
            with open(path, errors="replace") as text:
                for name in DEFINITION.findall(text.read()):
                    where[name].add(path)
    return {name: paths.pop() for name, paths in where.items() if len(paths) == 1}


def named(one, other, alone):
    """Whether either file writes a path to the other's module or calls a
    function only the other defines. Read by eye where it says neither."""
    found = []
    for reader, read in ((one, other), (other, one)):
        crate, names = module_paths(read)
        with open(reader) as text:
            body = text.read()
        own = short(reader).startswith(crate + "/")
        by_path = any(
            name in body for name in names if own or not name.startswith(("crate::", "super::"))
        )
        calls = sorted(
            {name for name, path in alone.items() if path == read and re.search(rf"\b{name}\(", body)}
        )
        reader_name = short(reader).split("/")[-1]
        if by_path or calls:
            found.append(f"{reader_name} " + ("names it" if by_path else f"calls {len(calls)}"))
    return "; ".join(found) or "neither"


if __name__ == "__main__":
    table = rows()
    totals(table)
    szz(table)
    landing(table)
    pairs()
