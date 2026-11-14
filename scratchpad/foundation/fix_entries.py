"""Writes the entries of programs in the order of the declaration, named
where the callee runs (`language/syntax.md`, Application), by applying the
fixes of LUS2058 and LUS2059 in rounds until none is left.

    cd compiler && cargo build -p luminus_cli
    python3 scratchpad/foundation/fix_entries.py PATH...
    python3 scratchpad/foundation/fix_entries.py --std

A PATH is a program of `tests/` or a folder of them, each run as the
runner of `tests/` runs it: a `.lus` file alone, or a folder that holds
`main.lus`, whose folders are its roots and whose own files its paths.
Every run has `std=tests/std` but where its folder has a `std` of its own or
lists its roots. Only the files of the program are written. `--std` writes
`tests/std`, checked through a program that reaches each of its modules.

An entry that is the bare name of another binder has no fix, since only the
program knows which of the two it meant: each is printed as `NOFIX`, to
write by hand with the meaning it had. A mark on a line whose entries moved
is read by hand too.
"""
import json
import os
import re
import subprocess
import sys
import tempfile

REPOSITORY = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LUMINUS = os.path.join(REPOSITORY, 'compiler/target/debug/luminus')
STD = os.path.join(REPOSITORY, 'tests/std')
CODES = {'LUS2058', 'LUS2059'}


def programs(path):
    """The programs under a path, each a file or a folder with main.lus."""
    if os.path.isfile(path):
        yield path
        return
    for root, folders, files in os.walk(path):
        if 'main.lus' in files:
            yield root
            folders[:] = []
            continue
        folders[:] = sorted(folder for folder in folders if os.path.join(root, folder) != STD)
        for name in sorted(files):
            if name.endswith('.lus'):
                yield os.path.join(root, name)


def command(program):
    """The command that checks a program as the runner of tests/ does."""
    roots, paths = [], [program]
    if os.path.isdir(program):
        with open(os.path.join(program, 'main.lus')) as main:
            listed = [(m.group(1), os.path.join(program, m.group(2)))
                      for m in re.finditer(r'//~ ROOT (\S+)=(\S+)', main.read())]
        roots = listed or [(name, os.path.join(program, name)) for name in sorted(os.listdir(program))
                           if os.path.isdir(os.path.join(program, name))]
        if not listed and not any(name == 'std' for name, _ in roots):
            roots.append(('std', STD))
        paths = [os.path.join(program, name) for name in sorted(os.listdir(program)) if name.endswith('.lus')]
    else:
        roots = [('std', STD)]
    line = [LUMINUS, 'check', '--format', 'json']
    for name, folder in roots:
        line += ['--root', f'{name}={folder}']
    return line + paths


def diagnostics(program):
    out = subprocess.run(command(program), capture_output=True, text=True, timeout=300,
                         cwd=REPOSITORY).stdout
    found = []
    for line in out.splitlines():
        try:
            item = json.loads(line)
        except json.JSONDecodeError:
            continue
        if item.get('code') in CODES:
            found.append(item)
    return found


def owned(path, program, std):
    full = os.path.realpath(os.path.join(REPOSITORY, path))
    if std:
        return full.startswith(STD + os.sep)
    base = os.path.realpath(program)
    return (full == base or full.startswith(base + os.sep)) and not full.startswith(STD + os.sep)


def fix(program, std=False):
    """Applies rounds of fixes to one program, as `FixRound` takes them:
    a fix whose edit meets one taken before waits for the next round."""
    left = []
    for _ in range(30):
        taken, applied, left = {}, 0, []
        for item in diagnostics(program):
            edits = item['edits']
            if not edits:
                left.append(item)
                continue
            if not all(owned(edit['file'], program, std) for edit in edits):
                continue
            spans = [(edit['file'], edit['start']['offset'], edit['end']['offset']) for edit in edits]
            if any(start < end_taken and start_taken < end or start == start_taken
                   for file, start, end in spans
                   for start_taken, end_taken, _ in taken.get(file, [])):
                continue
            for edit in edits:
                taken.setdefault(edit['file'], []).append(
                    (edit['start']['offset'], edit['end']['offset'], edit['replacement']))
            applied += 1
        if not applied:
            break
        for path, edits in taken.items():
            full = os.path.join(REPOSITORY, path)
            with open(full, 'rb') as source:
                data = source.read()
            for start, end, replacement in sorted(edits, reverse=True):
                data = data[:start] + replacement.encode() + data[end:]
            with open(full, 'wb') as target:
                target.write(data)
    for item in left:
        if owned(item['file'], program, std):
            print(f"NOFIX {item['code']} {item['file']}:{item['start']['line']}:{item['start']['column']}")


def main():
    if sys.argv[1:] == ['--std']:
        modules = sorted(name[:-4] for name in os.listdir(STD) if name.endswith('.lus'))
        with tempfile.TemporaryDirectory() as folder:
            program = os.path.join(folder, 'all.lus')
            with open(program, 'w') as reach:
                reach.write(''.join(f'module_{name} = std.{name};\n' for name in modules))
            fix(program, std=True)
        return
    for path in sys.argv[1:]:
        for program in programs(os.path.abspath(path)):
            fix(program)


main()
