"""Edits for the move of the waits: exact replacements and marks.

Import from a heredoc run in `compiler/crates`:
    import sys; sys.path.insert(0, '../../scratchpad/structure'); from edit import *
"""
import re


def r(path, old, new, count=1):
    text = open(path).read()
    found = text.count(old)
    if found != count:
        raise SystemExit(f"{path}: {found} matches, not {count}, of:\n{old}")
    open(path, 'w').write(text.replace(old, new))


def mark_lines(lines, at):
    """The lines of the mark that starts at `at`: it and the `//` lines
    after it that are no mark of their own."""
    end = at + 1
    while end < len(lines) and re.match(r'\s*// ', lines[end]) and 'tidy(' not in lines[end]:
        end += 1
    return at, end


def unmark(path, rule, item):
    """Drops the mark of `rule` (as `waits stop_waits`) above the item
    whose line starts with `item` (after spaces)."""
    lines = open(path).read().split('\n')
    marks = [n for n, line in enumerate(lines) if f'// tidy({rule}):' in line]
    for n in marks:
        _, end = mark_lines(lines, n)
        rest = end
        while rest < len(lines) and re.match(r'\s*(//|#\[)', lines[rest]):
            rest += 1
        if lines[rest].strip().startswith(item):
            del lines[n:end]
            open(path, 'w').write('\n'.join(lines))
            return
    raise SystemExit(f"{path}: no mark {rule} above {item}")


def mark(path, item, rule, reason, width=100):
    """Writes the mark `// tidy(rule): reason` directly above the item
    whose line starts with `item`, after its `///` lines and attributes."""
    lines = open(path).read().split('\n')
    at = [n for n, line in enumerate(lines) if line.strip().startswith(item)]
    if len(at) != 1:
        raise SystemExit(f"{path}: {len(at)} items {item}")
    n = at[0]
    indent = lines[n][: len(lines[n]) - len(lines[n].lstrip())]
    words = f'// tidy({rule}): {reason}'.split(' ')
    out, line = [], indent
    for word in words:
        if line.strip() and len(line) + 1 + len(word) > width:
            out.append(line)
            line = indent + '// ' + word
        else:
            line = line + (' ' if line.strip() else '') + word
    out.append(line)
    lines[n:n] = out
    open(path, 'w').write('\n'.join(lines))


def use(path, line):
    """Adds `use line;` before the file's first `use`."""
    lines = open(path).read().split('\n')
    n = next(n for n, text in enumerate(lines) if text.startswith('use '))
    lines.insert(n, f'use {line};')
    open(path, 'w').write('\n'.join(lines))
