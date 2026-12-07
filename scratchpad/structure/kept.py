"""Rewrites the arms of each `match` over `keeping(..)` to `Kept`.
Run in `compiler/crates`: python3 ../../scratchpad/structure/kept.py FILE..."""
import re, sys

def closing(text, at):
    depth = 0
    for n in range(at, len(text)):
        c = text[n]
        if c in '([{': depth += 1
        elif c in ')]}':
            depth -= 1
            if depth == 0: return n
    raise ValueError

def rewrite_head(head, questioned):
    # Tokens Ok( / Err( and their paren depth; rewrite at depth 0 for `?`,
    # at depth 1 inside an outer `Ok(` otherwise.
    out, n, stack = [], 0, []
    while n < len(head):
        m = re.match(r'(Ok|Err)\(', head[n:])
        if m and (n == 0 or not (head[n-1].isalnum() or head[n-1] in '_:')):
            word = m.group(1)
            depth = len(stack)
            target = (questioned and depth == 0) or (not questioned and depth == 1 and stack[-1] == 'Ok')
            if target:
                out.append('Kept::Answer(' if word == 'Ok' else 'Kept::Waits(')
            else:
                out.append(m.group(0))
            stack.append(word)
            n += len(m.group(0))
            continue
        c = head[n]
        if c in '([{': stack.append(c)
        elif c in ')]}': stack.pop()
        out.append(c)
        n += 1
    return ''.join(out)

for path in sys.argv[1:]:
    text = open(path).read()
    at = 0
    while True:
        k = text.find('keeping(', at)
        if k < 0: break
        if text[k-1] not in '.:': at = k + 1; continue
        call_end = closing(text, k + len('keeping'))
        rest = text[call_end + 1:]
        m = re.match(r'(\)*)(\?)?\s*\{', rest)
        if not m:
            at = call_end; continue
        questioned = bool(m.group(2))
        body_open = call_end + 1 + m.end() - 1
        body_close = closing(text, body_open)
        body = text[body_open + 1:body_close]
        # Arms at depth 0 of the body: a head runs to its `=>`.
        pieces, n, depth, start, in_head = [], 0, 0, 0, True
        while n < len(body):
            c = body[n]
            if in_head and body.startswith('=>', n) and depth == 0:
                pieces.append(rewrite_head(body[start:n], questioned))
                start = n; in_head = False; n += 2; continue
            if c in '([{': depth += 1
            elif c in ')]}': depth -= 1
            if not in_head and depth == 0 and c in ',}':
                # end of the arm's body: a `,` or the `}` of a block body
                end = n + 1
                if c == '}' and body.startswith(',', end): end += 1
                pieces.append(body[start:end]); start = end; in_head = True
            n += 1
        pieces.append(body[start:])
        text = text[:body_open + 1] + ''.join(pieces) + text[body_close:]
        at = body_open + 1
    open(path, 'w').write(text)
    print(path)
