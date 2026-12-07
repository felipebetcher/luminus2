# Wraps the call of a part's door on a flagged line (or the next 3) as Ok(call?).
import re, sys, subprocess, os
os.chdir('/Users/me/.t3/worktrees/luminus2/t3-3c92b60b-aefab21b6e8f510d/compiler')
out = subprocess.run("CARGO_BUILD_JOBS=4 cargo check -q -j 4 -p luminus_checker 2>&1", shell=True, capture_output=True, text=True).stdout
sites = []
lines = out.splitlines()
for i, l in enumerate(lines):
    if l.startswith('error['):
        for m in lines[i+1:i+3]:
            mm = re.match(r'\s*--> (crates/luminus_checker/src/\S+):(\d+):(\d+)', m)
            if mm:
                sites.append((l[:40], mm.group(1), int(mm.group(2)))); break
call = re.compile(r'(crate::walk::entries::)?\b(infer|check_against|infer_meeting)\(')
done = set()
for kind, f, n in sites:
    src = open(f).read().split('\n')
    for k in range(n-1, min(n+3, len(src))):
        m = call.search(src[k])
        if not m: continue
        s = src[k]; depth = 0; j = m.end()-1
        while j < len(s):
            if s[j] == '(': depth += 1
            elif s[j] == ')':
                depth -= 1
                if depth == 0: break
            j += 1
        if j >= len(s) or (f, k) in done: break
        src[k] = s[:m.start()] + 'Ok(' + s[m.start():j+1] + '?)' + s[j+1:]
        done.add((f, k)); print('wrapped', f, k+1, kind); break
    else:
        print('UNHANDLED', f, n, kind)
    open(f, 'w').write('\n'.join(src))
print(len(sites), 'errors')
