"""Drops each mark the tidy says excuses nothing, of the rules given.
Run in `compiler`: cargo run -q -p luminus_tidy 2>&1 | python3 ../scratchpad/structure/stale.py waits"""
import re, sys
sys.path.insert(0, '../scratchpad/structure')
from edit import mark_lines
rules = sys.argv[1:]
found = {}
for line in sys.stdin:
    m = re.match(r'marks: (\S+):(\d+): tidy\(([^)]*)\): excuses nothing', line)
    if m and m.group(3).split(' ')[0] in rules:
        found.setdefault(m.group(1), []).append((int(m.group(2)), m.group(3)))
for path, marks in found.items():
    full = 'crates/' + path
    lines = open(full).read().split('\n')
    for line, rule in sorted(marks, reverse=True):
        at = line - 1
        assert f'tidy({rule})' in lines[at], (path, line, lines[at])
        start, end = mark_lines(lines, at)
        del lines[start:end]
    open(full, 'w').write('\n'.join(lines))
    print(path, len(marks))
