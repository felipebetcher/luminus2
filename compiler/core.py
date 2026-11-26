#!/usr/bin/env python3
"""The net `core`, run and counted (`tests/CLAUDE.md`, The core against the marks).

    python3 -I compiler/core.py run [FILTER]... [OPTION]...
    python3 -I compiler/core.py count [COMMIT]
    python3 -I compiler/core.py compare BASE [TIP]

`run` runs the net over the programs the filters name, as
`cargo test -p luminus_cli --test programs -- net=core` takes them, and
its options (`library=fresh`, `definition=NAME`, `seeds=A,B`), then says the
instructions it took and the most memory it held. `seconds=N` sets the
run's limit, for a run meant to take long. The library is checked
once for a build of the compiler and kept; every later run of that build
takes it in about a tenth of a second. One program, or one definition of
the library alone:

    core.py run matching/deep.lus
    core.py run definition=u32                  # the block of the library that writes u32
    LUMINUS_MEASURE=/tmp/m core.py run definition=u32    # what its run cost
    LUMINUS_TRACE=/tmp/t core.py run definition=u32      # what its run did
    LUMINUS_TRACE='/tmp/t choice conflict root' core.py run definition=u32
                                                # only the trials, conflicts and roots
    core.py run matching/deep.lus definition=u32 seeds=1,2,3,4,5,6,7,8
                                                # both again in eight drawn orders

Every run's whole output is kept, its path said at its end, in
`core-runs` beside the counts. The core says the same in every order, so
a run of the same build, over the same tests and library, with the same
options and `LUMINUS_` variables, is answered from what it said: read a
kept output with `grep` in place of running again to see another part of
it. A run with `LUMINUS_MEASURE` or `LUMINUS_TRACE` is always made, for
the file it writes. `LUMINUS_TRACE` is the file, then the words that
select what is written: classes (`run ask answer read tell hole post
group choice conflict root`), `block=NAME`, `hole=N`, `has=TEXT`
(`luminus_machine`, `trace.rs`; `tests/CLAUDE.md`, A trace of a run). It
is no part of the key of the kept library, so a run traced checks
nothing again.

`run library=failing` writes what the library's check found wrong,
each at its file and line with its way, and blocks not checked for a
name that failed: which of the library's blocks do not stand, and why,
read from the record of a build with no check again. A count keeps the
same lines, and `compare` says where they moved.

`count` is the count of a commit: a line for each program, its name and
`passes` or each way it fails, and a line `library` with the library's
blocks and those that stand. A commit's count is made once and kept,
in the cache every worktree reads, `$XDG_CACHE_HOME/luminus/core-counts/`,
by default `~/.cache/luminus/core-counts/`, one file named by its SHA.
With no commit, the count is the worktree's: kept as its head's where the
compiler, the library and the tests are as the head has them, and made
again each time otherwise. A commit other than the head is read where it
is kept, and is made by a `count` in a worktree at that commit.

`compare` compares two counts: how many pass, how many of the library's
blocks stand, and each program whose line moved. TIP is a commit, or
else the worktree's count. A session's before is the count of its base:

    core.py compare $(git merge-base HEAD origin/explore/engine-rust)

Every run has a limit in seconds of its own, chosen for it: ten times
what the same run took the last time it ended, and at least thirty
seconds; ten minutes where it never ended before. A program that takes a
second and goes on for an hour is stopped at thirty seconds, and the
rest go on; nothing bounds a count as a whole. The times are kept in
`core-seconds` beside the counts, for every worktree; a run the limit
stopped keeps the time it had. What a run costs is read in instructions
retired, never in time (`scratchpad/kernel-on-machine/RUST.md`, Checks),
and `run` and `count` say them.

The compiler is built first, with three jobs. The library is checked in
a run of its own, under its own limit, where this build has no record of
it. A count then runs each program in a process of its own, on one
thread, four at a time, under the cap of 4 GB: a program the cap stops
is counted `past the cap`, one its limit stops `past its limit`, and the
rest are counted all the same. The whole count with the library kept is
about 1.4x10^12 instructions; the library checked, 0.43x10^12 more.
"""

import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

COMPILER = Path(__file__).resolve().parent
ROOT = COMPILER.parent
TESTS = ROOT / "tests"
CAPPED = COMPILER / "capped.py"
CAP = "4"
# A run's limit: so many times what it took the last time it ended, and
# at least so many seconds; where it never ended, UNKNOWN seconds.
TIMES_OVER, FLOOR, UNKNOWN = 10, 30, 600
# The threads of a run; a count's processes at once, each on one thread.
THREADS = "4"
PROCESSES = 4
PAST_THE_CAP = "past the cap"
# The variables that name a file a run writes beside its output: a run
# with one is always made, for the file.
TRACED = {"LUMINUS_MEASURE", "LUMINUS_TRACE"}
# A name no block of the library writes: the net run with it checks the
# library where it is not kept, and runs nothing else.
LIBRARY_ALONE = "definition=core.py: the library alone"


def cache():
    home = os.environ.get("XDG_CACHE_HOME") or os.path.join(os.environ["HOME"], ".cache")
    return Path(home) / "luminus" / "core-counts"


def kept_seconds():
    """What each run took the last time it ended, by its name."""
    path = cache().parent / "core-seconds"
    if not path.exists():
        return {}
    return {name: float(took) for name, took in
            (line.split("\t") for line in path.read_text().splitlines() if "\t" in line)}


def keep_seconds(found):
    """`found` written over the times kept; another session's runs between
    the read and the write may be lost, which costs a limit of its own."""
    if not found:
        return
    path = cache().parent / "core-seconds"
    path.parent.mkdir(parents=True, exist_ok=True)
    seconds = {**kept_seconds(), **found}
    writing = path.with_name(f".core-seconds.{os.getpid()}")
    writing.write_text("".join(f"{name}\t{took:.2f}\n" for name, took in sorted(seconds.items())))
    writing.replace(path)


def limit(name, seconds):
    """The limit of the run `name`, in seconds."""
    took = seconds.get(name)
    return UNKNOWN if took is None else max(FLOOR, TIMES_OVER * took)


def git(*arguments):
    return subprocess.run(["git", *arguments], cwd=ROOT, capture_output=True, text=True,
                          check=True).stdout.strip()


def build():
    """Builds the program of the tests, three jobs, and gives its path."""
    environment = dict(os.environ, CARGO_BUILD_JOBS="3")
    built = subprocess.run(
        ["cargo", "test", "-p", "luminus_cli", "--test", "programs", "--no-run",
         "--message-format=json-render-diagnostics"],
        cwd=COMPILER, env=environment, stdout=subprocess.PIPE, text=True)
    if built.returncode != 0:
        sys.exit("core.py: the build failed")
    for line in built.stdout.splitlines():
        message = json.loads(line)
        if message.get("reason") == "compiler-artifact" and message.get("executable") \
                and message["target"]["name"] == "programs":
            return message["executable"]
    sys.exit("core.py: the build gave no program of the tests")


def counted(said):
    """The counts `/usr/bin/time -l` says of a run, by their name."""
    counts = {}
    for line in said.splitlines():
        parts = line.split(None, 1)
        if len(parts) == 2 and parts[0].isdigit():
            counts[parts[1].strip()] = int(parts[0])
    return counts


def once(program, arguments, seconds, threads, quiet, traced=True):
    """The net run once under its limit of `seconds`: its exit, the seconds
    it took, its counts, and what it said where `quiet`. Where `quiet` is
    "tee", what it says is shown as it says it and given back too."""
    with tempfile.TemporaryDirectory() as directory:
        times = Path(directory) / "times"
        command = [sys.executable, "-I", str(CAPPED), "--cap", CAP, "--seconds", f"{seconds:g}",
                   "/usr/bin/time", "-l", "-o", str(times), program, "net=core", *arguments]
        environment = dict(os.environ, LUMINUS_THREADS=threads)
        if not traced:
            environment.pop("LUMINUS_TRACE", None)
        started = time.monotonic()
        if quiet == "tee":
            said = []
            with subprocess.Popen(command, env=environment, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True) as running:
                for line in running.stdout:
                    sys.stderr.write(line)
                    said.append(line)
            code, said = running.returncode, "".join(said)
        else:
            output = subprocess.PIPE if quiet else None
            done = subprocess.run(command, env=environment, stdout=output, stderr=output,
                                  text=True)
            code, said = done.returncode, (done.stderr or "") if quiet else ""
        took = time.monotonic() - started
        counts = counted(times.read_text()) if times.exists() else {}
    return code, took, counts, said


def library(program, seconds):
    """The library checked in a run of its own where this build keeps no
    record of it, untraced; the seconds a run of a program then takes it
    in more, which is none where it is kept."""
    code, took, counts, said = once(program, [LIBRARY_ALONE], limit("library", seconds),
                                    THREADS, quiet=True, traced=False)
    if code == 124:
        sys.exit(f"core.py: the library passed its limit of {limit('library', seconds):g} s")
    if code == 137:
        sys.exit("core.py: the library passed the cap")
    if "the library is checked" in said:
        keep_seconds({"library": took})
        print(f"core.py: the library checked and kept, "
              f"{counts.get('instructions retired', 0) / 1e9:,.0f}x10^9 instructions",
              file=sys.stderr)
    return took if "the library is not kept" in said else 0


# How many runs' outputs are kept, the latest.
OUTPUTS_KEPT = 200


def run_key(program, arguments):
    """What a run's output follows from: the build, the sources of the
    tests and the library, the arguments and the variables that change how
    the engine runs. The core says the same in every order, so a run with
    the same key says the same."""
    key = hashlib.blake2b(digest_size=16)
    built = Path(program).stat()
    key.update(f"{program}\0{built.st_size}\0{built.st_mtime_ns}\0".encode())
    for folder in (TESTS, ROOT / "library"):
        for file in sorted(folder.rglob("*")):
            if file.is_file():
                key.update(str(file.relative_to(ROOT)).encode() + b"\0" + file.read_bytes())
    key.update("\0".join(arguments).encode())
    for variable in sorted(name for name in os.environ if name.startswith("LUMINUS_")):
        key.update(f"\0{variable}={os.environ[variable]}".encode())
    return key.hexdigest()


def outputs():
    return cache().parent / "core-runs"


def run(arguments):
    """The net over the filters and options, under the run's limit, and
    what it took. Its whole output is kept, and a run with the same key is
    answered from it: a run that only shows what another already said is
    never made. A run that traces the engine to a file (`LUMINUS_MEASURE`)
    is always made, for the file."""
    chosen = [argument for argument in arguments if argument.startswith("seconds=")]
    arguments = [argument for argument in arguments if not argument.startswith("seconds=")]
    program = build()
    kept = outputs() / run_key(program, arguments)
    if kept.exists() and not TRACED & set(os.environ):
        code, said = kept.read_text().split("\n", 1)
        sys.stderr.write(said)
        print(f"core.py: this build ran this before, with these sources and options; "
              f"its output, above, is in {kept}", file=sys.stderr)
        sys.exit(int(code))
    seconds = kept_seconds()
    more = 0 if "library=fresh" in arguments else library(program, seconds)
    name = " ".join(arguments)
    bound = float(chosen[-1].split("=", 1)[1]) if chosen else limit(name, seconds) + more
    code, took, counts, said = once(program, arguments, bound, THREADS, quiet="tee")
    if code == 124:
        print(f"core.py: {name} passed its limit of {bound:g} s", file=sys.stderr)
    else:
        keep_seconds({name: took - more})
    held = counts.get("peak memory footprint", 0)
    said += (f"core.py: {counts.get('instructions retired', 0) / 1e9:,.0f}x10^9 instructions, "
             f"{held / 2**30:.2f} GB held at most\n")
    print(said.splitlines()[-1], file=sys.stderr)
    if code not in (124, 137):
        outputs().mkdir(parents=True, exist_ok=True)
        kept.write_text(f"{code}\n{said}")
        for old in sorted(outputs().iterdir(), key=lambda file: file.stat().st_mtime)[:-OUTPUTS_KEPT]:
            old.unlink(missing_ok=True)
        print(f"core.py: the whole output is kept in {kept}; read it there rather than "
              f"run again", file=sys.stderr)
    sys.exit(code)


def clean():
    """Whether the compiler, the library and the tests are as the head has them."""
    return git("status", "--porcelain", "--", "compiler", "library", "tests") == ""


def count(commit):
    """The count of a commit, kept; or of the worktree, where commit is None."""
    head = git("rev-parse", "HEAD")
    sha = git("rev-parse", "--verify", f"{commit}^{{commit}}") if commit else head
    kept = cache() / sha
    if kept.exists():
        return kept.read_text()
    if commit and sha != head:
        sys.exit(f"core.py: no count of {sha[:8]} is kept: run `core.py count` in a "
                 "worktree at that commit")
    keep = clean()
    program = build()
    lines = counted_lines(program)
    if keep:
        kept.parent.mkdir(parents=True, exist_ok=True)
        writing = kept.with_name(f".{sha}.{os.getpid()}")
        writing.write_text(lines)
        writing.replace(kept)
    else:
        print("core.py: the worktree differs from its head, so this count is not kept",
              file=sys.stderr)
    return lines


def counted_lines(program):
    """Each program run in a process of its own under its limit, four at
    once; the lines of all, in the order of the names."""
    seconds = kept_seconds()
    more = library(program, seconds)
    names = [name for folder in sorted(path.name for path in TESTS.iterdir()
                                       if path.is_dir() and path.name != "syntax")
             for name in programs_under(f"{folder}/")]

    def one(name):
        bound = limit(name, seconds) + more
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "lines"
            code, took, counts, _ = once(program, [name, f"lines={out}"], bound, "1", quiet=True)
            written = out.read_text() if out.exists() else None
        return name, bound, code, took, counts, written

    lines, library_lines, failures, found, instructions, held = {}, set(), set(), {}, 0, 0
    with ThreadPoolExecutor(PROCESSES) as pool:
        for name, bound, code, took, counts, written in pool.map(one, names):
            instructions += counts.get("instructions retired", 0)
            held = max(held, counts.get("peak memory footprint", 0))
            if code == 124:
                lines[name] = f"{name}\tpast its limit of {bound:g} s"
                print(f"core.py: {name} passed its limit of {bound:g} s", file=sys.stderr)
                continue
            if code == 137:
                lines[name] = f"{name}\t{PAST_THE_CAP}"
                print(f"core.py: {name} {PAST_THE_CAP}", file=sys.stderr)
                continue
            if written is None:
                sys.exit(f"core.py: {name} wrote no count (exit {code})")
            found[name] = took - more
            failed = []
            for line in written.splitlines():
                if line.split("\t", 1)[0] == "library":
                    library_lines.add(line)
                elif line.startswith("library: "):
                    failed.append(line)
                else:
                    lines[line.split("\t", 1)[0]] = line
            failures.add("\n".join(failed))
    keep_seconds(found)
    if len(library_lines) != 1 or len(failures) > 1:
        sys.exit(f"core.py: the runs counted the library differently: {sorted(library_lines)}")
    print(f"core.py: the count took {instructions / 1e9:,.0f}x10^9 instructions, "
          f"{held / 2**30:.2f} GB held at most in one process", file=sys.stderr)
    failed = failures.pop() if failures else ""
    return ("".join(f"{lines[name]}\n" for name in sorted(lines)) + library_lines.pop() + "\n"
            + (failed + "\n" if failed else ""))


def programs_under(folder):
    """The programs of a folder, as the net names them: a `.lus` file, or a
    folder that holds a `main.lus` (`luminus_cli/tests/runner`, `collect`)."""
    names = []

    def collect(directory, under):
        for path in sorted(directory.iterdir()):
            name = under + path.name
            if path.is_dir():
                if (path / "main.lus").is_file():
                    names.append(name)
                else:
                    collect(path, name + "/")
            elif name.endswith(".lus"):
                names.append(name)

    collect(TESTS / folder, folder)
    return names


def parse(text):
    """A count's programs, its line of the library, and what the library's
    check found wrong, each by its place; a count made before those were
    kept has none."""
    lines = [line.split("\t") for line in text.splitlines() if line]
    programs = {line[0]: line[1:] for line in lines if not line[0].startswith("library")}
    library = next(line[1:] for line in lines if line[0] == "library")
    failures = {}
    for line in lines:
        if line[0].startswith("library: "):
            failures.setdefault(line[0][len("library: "):], []).extend(line[1:])
    return programs, library, failures


def compare(base, tip):
    before, library_before, failed_before = parse(count(base))
    after, library_after, failed_after = parse(count(tip))
    passing = lambda counted: sum(ways == ["passes"] for ways in counted.values())
    print(f"programs that pass: {passing(before)} of {len(before)} -> "
          f"{passing(after)} of {len(after)}")
    print(f"library blocks that stand: {library_before[1]} of {library_before[0]} -> "
          f"{library_after[1]} of {library_after[0]}")
    for name in sorted(set(before) | set(after)):
        old, new = before.get(name), after.get(name)
        if old == new:
            continue
        written = lambda ways: "absent" if ways is None else "; ".join(ways)
        print(f"  {name}: {written(old)} -> {written(new)}")
    if failed_before and failed_after:
        print("what the library's check found wrong, where it moved:")
        for place in sorted(set(failed_before) | set(failed_after)):
            old, new = failed_before.get(place), failed_after.get(place)
            if old != new:
                written = lambda ways: "nothing" if ways is None else "; ".join(ways)
                print(f"  {place}: {written(old)} -> {written(new)}")


def main():
    arguments = sys.argv[1:]
    if not arguments:
        sys.exit(__doc__)
    command, rest = arguments[0], arguments[1:]
    if command == "run":
        run(rest)
    elif command == "count" and len(rest) <= 1:
        sys.stdout.write(count(rest[0] if rest else None))
    elif command == "compare" and 1 <= len(rest) <= 2:
        compare(rest[0], rest[1] if len(rest) == 2 else None)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
