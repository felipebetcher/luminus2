"""Counts, from the ACCOUNT41 lines of a run (`account41.patch`, under
`ONE_ACCOUNT_41=1`), the questions the search asks where an entry of the
check is open, how many of them meet, past the last statement the
engine finished, a class that waits at an entry (a read that decides
which positions are entered) or at a binding, a subject or a callee (a
read a use could make later), and how many events lie past that
statement."""
import sys

questions = at_entry = later = only_later = 0
past = []
for line in open(sys.argv[1]):
    words = line.split()
    if not words or words[0] != "ACCOUNT41":
        continue
    entry, use = words[1] == "true", words[2] == "true"
    questions += 1
    at_entry += entry
    later += use
    only_later += use and not entry
    past.append(int(words[3]))
past.sort()
print("questions where an entry is open", questions)
print("meet a class that waits at an entry", at_entry)
print("at a binding, a subject or a callee", later, "only there", only_later)
if past:
    print("events past the last finished statement: median", past[len(past) // 2],
          "most", past[-1], "in all", sum(past))
