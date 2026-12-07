"""Rebuilds each failing rewritten program the meetings print (`  | `
lines: the declarations the rewrite adds, then the statements it
rewrote) into a whole file: the program as written, each statement the
print holds put in place of the one of its name. Reads a run's output
and the folder of the programs; writes `remaining/`."""
import re, os, sys

def statements(lines):
    """The top-level statements, each by the name it binds, in order."""
    chunks = []
    for line in lines:
        if re.match(r"[A-Za-z_(]", line) or not chunks:
            chunks.append([line])
        else:
            chunks[-1].append(line)
    return chunks

def name(chunk):
    found = re.match(r"\s*(external\s+)?([^=:]*?)\s*[=:]", chunk[0])
    return found.group(2) if found else chunk[0]

out = open(sys.argv[1]).read().splitlines()
tests = sys.argv[2]
os.makedirs('remaining', exist_ok=True)
i = 0
while i < len(out):
    m = re.match(r"FAILED (\S+) (\S+)$", out[i])
    if not m:
        i += 1
        continue
    prog, rewrite = m.groups()
    j = i + 1
    body = []
    while j < len(out) and not out[j].startswith(("FAILED", "meetings:")):
        if out[j].startswith("  | "):
            body.append(out[j][4:])
        elif out[j] == "  |":
            body.append("")
        j += 1
    i = j
    if not body:
        continue
    printed = {name(chunk): chunk for chunk in statements(body)}
    whole = []
    for chunk in statements(open(os.path.join(tests, prog)).read().splitlines()):
        whole.extend(printed.pop(name(chunk), chunk))
    added = [line for chunk in printed.values() for line in chunk]
    file = prog.replace('/', '_').replace('.lus', '') + '__' + rewrite + '.lus'
    open('remaining/' + file, 'w').write("\n".join(added + whole) + "\n")
