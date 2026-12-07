"""Counts, from the ACCOUNT3 lines of a run (`account3.patch`, under
`ONE_ACCOUNT_3=1`), how often a part walked later is taken up and how
many events of the log follow its mark when it is, with the most and
the median; how many questions the search asks where the engine could
not run; and how many events the index reads."""
import sys
from collections import Counter, defaultdict

epoch = defaultdict(int)
stood = Counter()
taken = Counter()
after = []
asked = classes_wait = in_attempt = either = 0
readings = read = again = 0
before = []
logged = []
for line in open(sys.argv[1]):
    words = line.split()
    if len(words) < 3 or words[0] != "ACCOUNT3":
        continue
    kind = words[1]
    if kind == "ASKED":
        asked += 1
        waits = words[2] == "false"
        attempt = int(words[3]) > 0
        classes_wait += waits
        in_attempt += attempt
        either += waits or attempt
        continue
    if kind == "READ":
        last, kept, length = map(int, words[2:5])
        readings += 1
        read += length - kept
        again += max(last - kept, 0)
        continue
    thread = words[2]
    if kind == "CLEAR":
        epoch[thread] += 1
        if len(words) > 3:
            logged.append(int(words[3]))
        continue
    key = (thread, epoch[thread], words[3], words[4])
    if kind == "STOOD":
        stood[key] += 1
        before.append(int(words[4]))
    else:
        taken[key] += 1
        after.append(int(words[5]) - int(words[4]) - 1)

def median(values):
    values = sorted(values)
    return values[len(values) // 2] if values else 0

times = list(taken.values())
print("marks", sum(stood.values()), "marks taken up", len(taken),
      "take-ups", sum(times))
print("take-ups of one mark: most", max(times, default=0), "median", median(times),
      "distribution", sorted(Counter(times).items()))
after.sort()
print("events after the mark at a take-up: sum", sum(after), "most", max(after, default=0),
      "median", median(after),
      "p90", after[len(after) * 9 // 10] if after else 0,
      "p99", after[len(after) * 99 // 100] if after else 0)
before.sort()
print("events before the mark: sum", sum(before), "most", max(before, default=0),
      "median", median(before))
print("events of the logs cleared: sum", sum(logged), "most", max(logged, default=0))
print("questions", asked, "where a class waits", classes_wait, "inside an attempt",
      in_attempt, "either", either)
print("readings of the index", readings, "events read", read, "read again", again)
