"""The structure of the compiler's code, measured: one command builds the
fact base from the toolchain and writes the measures.

Run, from the root of the repository:

    python3 tools/structure/structure.py

It needs Python 3.9 or later (its standard library only), and from rustup
the `rust-analyzer` of the toolchain the compiler pins, and the nightly
`driver/rust-toolchain.toml` pins with the compiler's own crates:

    (cd compiler && rustup component add rust-analyzer)
    (cd tools/structure/driver && rustup toolchain install)

The driver is written against that nightly's crates: moving the pin can
ask for changes to it.

What it does, in under a minute at four jobs:

1. `cargo metadata`: the packages, their targets and the dependencies each
   declares.
2. Builds `driver/` and runs `cargo check --workspace --all-targets` with
   it in place of `rustc`: the compiler's account of every item and every
   name (`driver/src/main.rs`).
3. `rust-analyzer scip`: rust-analyzer's index, the second source.
4. Loads both into the fact base, `compiler/target/structure/facts.sqlite`
   (`facts.py`), with the raw files beside it.
5. Writes the measures into `scratchpad/structure/` (`measures.py`), each
   table headed by the commit measured, the last that changed
   `compiler/` (`+changes` where the tree differs from it), and how exact
   its numbers are.

`--measures` skips steps 1 to 4 and measures the fact base as it is.

`propose.py` tests an assignment of modules and items to crates against
the fact base this builds (its first lines say how), and `pins.py` holds
the measures an organising step brought down at their pins.
"""

import datetime
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
# What runs is the source; no compiled copy is left beside it.
sys.dont_write_bytecode = True

import facts  # noqa: E402
import measures  # noqa: E402

REPOSITORY = os.path.dirname(os.path.dirname(HERE))
COMPILER = os.path.join(REPOSITORY, "compiler")
WORK = os.path.join(COMPILER, "target", "structure")
OUTPUT = os.path.join(REPOSITORY, "scratchpad", "structure")
JOBS = "4"


def pinned_nightly():
    """The nightly the driver is written against, as its toolchain file
    pins it."""
    with open(os.path.join(HERE, "driver", "rust-toolchain.toml"), encoding="utf-8") as handle:
        for line in handle:
            if line.startswith("channel"):
                return line.split("=", 1)[1].strip().strip('"')
    raise SystemExit("driver/rust-toolchain.toml pins no channel")


NIGHTLY = pinned_nightly()


def run(arguments, **options):
    print("+", " ".join(arguments), flush=True)
    return subprocess.run(arguments, check=True, **options)


def output(arguments, **options):
    return subprocess.run(arguments, check=True, capture_output=True, text=True, **options).stdout


def compiler_facts(metadata):
    """Builds the driver and compiles the workspace with it. The crates of
    the workspace are cleaned first, so that each is compiled and writes
    its facts; what they depend on outside it stays built."""
    driver_target = os.path.join(WORK, "driver")
    run(["cargo", f"+{NIGHTLY}", "build", "-q", "-j", JOBS,
         "--manifest-path", os.path.join(HERE, "driver", "Cargo.toml"),
         "--target-dir", driver_target])
    driver = os.path.join(driver_target, "debug", "structure_driver")
    folder = os.path.join(WORK, "compiler-facts")
    os.makedirs(folder, exist_ok=True)
    for name in os.listdir(folder):
        os.remove(os.path.join(folder, name))
    check_target = os.path.join(WORK, "check")
    packages = [package["name"] for package in metadata["packages"]]
    clean = ["cargo", f"+{NIGHTLY}", "clean", "-q", "--target-dir", check_target]
    for package in packages:
        clean += ["-p", package]
    run(clean, cwd=COMPILER)
    environment = dict(os.environ, RUSTC_WORKSPACE_WRAPPER=driver, STRUCTURE_FACTS=folder)
    run(["cargo", f"+{NIGHTLY}", "check", "-q", "-j", JOBS, "--workspace", "--all-targets",
         "--target-dir", check_target], cwd=COMPILER, env=environment)
    return folder


def index():
    path = os.path.join(WORK, "index.scip")
    run(["rust-analyzer", "scip", ".", "--output", path], cwd=COMPILER,
        env=dict(os.environ, CARGO_BUILD_JOBS=JOBS), stderr=subprocess.DEVNULL)
    return path


def main():
    os.makedirs(WORK, exist_ok=True)
    database = os.path.join(WORK, "facts.sqlite")
    if "--measures" not in sys.argv[1:]:
        metadata = json.loads(output(["cargo", "metadata", "--format-version", "1", "--no-deps"], cwd=COMPILER))
        # The code measured is named by the last commit that changed it,
        # which a commit elsewhere in the repository does not move.
        commit = output(["git", "log", "-1", "--format=%h", "--abbrev=9", "--", "compiler"],
                        cwd=REPOSITORY).strip()
        changed = output(["git", "status", "--porcelain", "--", "compiler"], cwd=REPOSITORY).strip()
        meta = {
            "commit": commit + ("+changes" if changed else ""),
            "measured": datetime.date.today().isoformat(),
            "rustc": output(["rustc", f"+{NIGHTLY}", "--version"]).strip(),
            "rust-analyzer": output(["rust-analyzer", "--version"], cwd=COMPILER).strip(),
        }
        folder = compiler_facts(metadata)
        # Of the files as compiled: the build may write `Cargo.lock`.
        meta["sources"] = facts.sources_digest(COMPILER)
        index_path = index()
        print("+ loading the fact base", flush=True)
        facts.build(database, metadata, COMPILER, folder, index_path, meta).close()
    measures.write_all(database, OUTPUT, COMPILER)


if __name__ == "__main__":
    main()
