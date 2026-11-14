#!/bin/zsh
# usage: run.sh FILE...   runs luminus check with a 60 s limit, prints one-line reports
D=scratchpad/foundation/audit/decisions/changes
for f in "$@"; do
  echo "=== $(basename $f)"
  ( compiler/target/debug/luminus check --root std=tests/std --format json $f 2>&1 | python3 -I -c '
import sys,json
for l in sys.stdin:
    l=l.strip()
    if not l: continue
    try: o=json.loads(l)
    except Exception: print(l[:200]); continue
    if "code" in o: print(o["code"], o["start"]["line"], o["message"][:110].replace("\n"," "))
    else: print(o)
' ) & pid=$!
  ( sleep 60; kill $pid 2>/dev/null ) 2>/dev/null & wd=$!
  wait $pid 2>/dev/null; kill $wd 2>/dev/null
done
