"""Lists the certificates whose two answers part in a trace of the
temporary prints (`ONE_ACCOUNT`): the line, and the dump of the log of
the member it is in when asked."""
import re, sys
lines = open(sys.argv[1]).read().splitlines()
for n, line in enumerate(lines):
    if not line.startswith("CERTIFY"):
        continue
    spent = re.search(r"spent: (None|Some\(Spot\(\d+\)\))", line).group(1)
    found = re.search(r"found (None|Some\(Spot\(\d+\)\))", line).group(1)
    if (spent == "None") != (found == "None"):
        print(n + 1, line)
