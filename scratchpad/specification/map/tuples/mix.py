"""Write a library rewritten but for the statements a list keeps as written.

usage: mix.py ORIGINAL_DIR REWRITTEN_DIR KEPT_FILE OUT_DIR
KEPT_FILE: lines `file statement cause`; `#` starts a comment."""
import os, re, sys
sys.path.insert(0, os.path.dirname(__file__))

def starts(lines):
    return [i for i, line in enumerate(lines)
            if line and not line[0].isspace() and line[0] not in ')}]' and not line.startswith('//')]

def name(line):
    m = re.match(r'(?:#\[[^\]]*\]\s*)?(?:public\s+)?(?:external\s+)?([A-Za-z_][A-Za-z_0-9]*)', line)
    return m.group(1) if m else None

def main():
    original, rewritten, kept_file, out = sys.argv[1:5]
    kept = set()
    for line in open(kept_file):
        line = line.split('#')[0].split()
        if len(line) >= 2:
            kept.add((line[0], line[1]))
    os.makedirs(out, exist_ok=True)
    used = set()
    for f in sorted(os.listdir(rewritten)):
        if not f.endswith('.lus'):
            continue
        a = open(os.path.join(original, f)).read().split('\n')
        b = open(os.path.join(rewritten, f)).read().split('\n')
        out_lines = list(b)
        s = starts(a) + [len(a)]
        for i in range(len(s) - 1):
            x, y = s[i], s[i + 1]
            n = name(a[x])
            if (f, n) in kept:
                out_lines[x:y] = a[x:y]
                used.add((f, n))
        open(os.path.join(out, f), 'w').write('\n'.join(out_lines))
    for k in sorted(kept - used):
        print('not found:', k)

main()
