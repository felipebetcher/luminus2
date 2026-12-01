"""Check each file of a folder with the library as written and rewritten, and
say the diagnostics that differ, each at the top-level statement it is in.

usage: compare.py LUMINUS ORIGINAL_LIBRARY REWRITTEN_LIBRARY [FILE...]
With no FILE, every file of the library but those kept out. The statements
kept.txt marks REFUSED-AS-WRITTEN, beside this file, are not compared."""
import os, re, subprocess, sys

MESSAGES = {}
KEPT_OUT = {'rounding.lus', 'system.lus', 'stream.lus'}

def statement_names(path):
    lines = open(path).read().split('\n')
    names = []
    current = 'a statement'
    for line in lines:
        if line and not line[0].isspace() and line[0] not in ')}]' and not line.startswith('//'):
            m = re.match(r'(?:#\[[^\]]*\]\s*)?(?:public\s+)?(?:external\s+)?([A-Za-z_][A-Za-z_0-9]*)', line)
            current = m.group(1) if m else line[:30]
        names.append(current)
    return names

def diagnostics(luminus, library, file):
    run = subprocess.run([luminus, 'check', '--root', f'std={library}', os.path.join(library, file)],
                         capture_output=True, text=True)
    out = run.stdout + run.stderr
    found = set()
    if 'panicked' in out:
        found.add(('PANIC', file, 0, out.strip().split('\n')[1][:120] if '\n' in out else out[:120]))
    code = None
    message = ''
    for line in out.split('\n'):
        m = re.match(r'(error|warning)\[(LUS\d+)\]: (.*)', line)
        if m:
            code = m.group(2)
            message = m.group(3)
            continue
        m = re.match(r'\s*--> (.*):(\d+):\d+', line)
        if m and code:
            path, number = m.group(1), int(m.group(2))
            name = os.path.basename(path)
            names = statement_names(os.path.join(library, name)) if os.path.exists(os.path.join(library, name)) else []
            statement = names[number - 1] if number - 1 < len(names) else '?'
            found.add((code, name, statement))
            MESSAGES[(code, name, statement)] = f'{number}: {message[:300]}'
            code = None
    return found, out

def refused():
    kept = set()
    for line in open(os.path.join(os.path.dirname(__file__), 'kept.txt')):
        line = line.split('#')[0].split()
        if len(line) >= 3 and line[2] == 'REFUSED-AS-WRITTEN':
            kept.add((line[0], line[1]))
    return kept

def main():
    luminus, original, rewritten = sys.argv[1:4]
    skip = refused()
    files = sys.argv[4:] or sorted(f for f in os.listdir(original) if f.endswith('.lus') and f not in KEPT_OUT)
    for file in files:
        before, _ = diagnostics(luminus, original, file)
        after, text = diagnostics(luminus, rewritten, file)
        for d in sorted(after - before, key=str):
            if len(d) == 3 and (d[1], d[2]) in skip:
                continue
            print(f'{file}: new {d}')
            if d in MESSAGES:
                print(f'    {MESSAGES[d]}')
        for d in sorted(before - after, key=str):
            if len(d) == 3 and (d[1], d[2]) in skip:
                continue
            print(f'{file}: gone {d}')

if __name__ == "__main__":
    main()
