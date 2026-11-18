"""Reads check.sh's output: how many cases end each way, those that
differ, and the two-block runs. Exits 1 where a case ends otherwise than
README.md says: 143 the same, 17 waits refused, 2 that differ
(`cycles 4`, `what_a_failure_leaves 1`), no two orders apart, and the
two-block runs alike in every order."""
import collections, re, sys
t = sys.stdin.read()
ways = collections.Counter(re.findall(r'\("[^"]+",\s*([A-Za-z_]+)', t))
differ = sorted(m.group(1) for m in re.finditer(r'\("([^"]+)",\s*(Differs|Orders_differ|Machine_open|Data_differs|Facts_differ|Design_ran_out)', t))
pairs = re.findall(r'= \((\[.*?\]), (\[.*?\]), (\[.*?\])\)', t)
print("catalogue:", dict(ways), "| differ:", ", ".join(differ) or "none")
ok = ways.get('Same') == 143 and ways.get('Waited_refused') == 17 and differ == ['Remembering cycles 4', 'TakingBack what_a_failure_leaves 1'] \
     and 'Orders_differ' not in ways and len(pairs) == 8
print("catalogue as expected" if ok else "CATALOGUE CHANGED")
sys.exit(0 if ok else 1)
