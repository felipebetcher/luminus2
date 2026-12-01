"""As bisect.py, over every file of a folder: the fewest top-level statements
of the rewritten folder whose rewrite keeps a failure.

usage: bisect_dir.py ORIGINAL_DIR REWRITTEN_DIR TARGET_DIR PATTERN -- COMMAND..."""
import os, subprocess, sys

def statements(lines):
    return [i for i, line in enumerate(lines)
            if line and not line[0].isspace() and line[0] not in ')}]' and not line.startswith('//')]

def main():
    original, rewritten, target, pattern = sys.argv[1:5]
    command = sys.argv[sys.argv.index('--') + 1:]
    files = sorted(f for f in os.listdir(rewritten) if f.endswith('.lus'))
    a = {f: open(os.path.join(original, f)).read().split('\n') for f in files}
    b = {f: open(os.path.join(rewritten, f)).read().split('\n') for f in files}
    changed = []
    for f in files:
        assert len(a[f]) == len(b[f]), f
        starts = statements(a[f]) + [len(a[f])]
        for i in range(len(starts) - 1):
            x, y = starts[i], starts[i + 1]
            if a[f][x:y] != b[f][x:y]:
                changed.append((f, x, y))
    def build(chosen):
        for f in files:
            out = list(a[f])
            for (g, x, y) in chosen:
                if g == f:
                    out[x:y] = b[f][x:y]
            open(os.path.join(target, f), 'w').write('\n'.join(out))
    def fails(chosen):
        build(chosen)
        run = subprocess.run(command, capture_output=True, text=True)
        return pattern in run.stdout + run.stderr
    assert fails(changed), 'the whole rewrite does not fail'
    chosen = changed
    n = 2
    while len(chosen) >= 2:
        size = max(1, len(chosen) // n)
        parts = [chosen[i:i + size] for i in range(0, len(chosen), size)]
        reduced = False
        for i in range(len(parts)):
            rest = [s for j, p in enumerate(parts) if j != i for s in p]
            if fails(rest):
                chosen = rest
                n = max(n - 1, 2)
                reduced = True
                break
        if not reduced:
            if n >= len(chosen):
                break
            n = min(len(chosen), n * 2)
    build(chosen)
    for (f, x, y) in chosen:
        print(f'{f} lines {x + 1}-{y}:')
        print('\n'.join(b[f][x:y]))

main()
