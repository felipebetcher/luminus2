"""Counts, from the ACCOUNT44 lines of a run under `ONE_ACCOUNT_44=1`
(branch `feat/search-driver-beside-index`), the four numbers of Account
4.4: the answers where the search's driver and the index differ; of the
index's partings from the final count, how many the driver has too; the
driver's own partings, each by its cause; and the events each reads.

Q kind agree answered waited past_open      (at each question)
C kind index_ok driver_ok waited past_open choice   (at the final count)
D events   (the driver, per question)    I events   (the index)"""
import sys
from collections import Counter

questions = Counter()
differ = Counter()
unanswered = Counter()
index_parted = Counter()
both_parted = Counter()
driver_right = Counter()
driver_causes = Counter()
checked = 0
driver_events = index_events = 0
for path in sys.argv[1:]:
    for line in open(path, errors="replace"):
        words = line.split()
        if len(words) < 2 or words[0] != "ACCOUNT44":
            continue
        tag = words[1]
        if tag == "Q":
            kind, agree, answered = words[2], words[3] == "true", words[4] == "true"
            questions[kind] += 1
            if not answered:
                unanswered[kind] += 1
            elif not agree:
                differ[kind] += 1
        elif tag == "C":
            kind, index_ok, driver_ok = words[2], words[3] == "true", words[4]
            waited, past_open, choice = words[5] == "true", words[6] == "true", words[7] == "true"
            checked += 1
            group = "choice" if choice else "other"
            if not index_ok:
                index_parted[group] += 1
                if driver_ok == "false":
                    both_parted[group] += 1
                elif driver_ok == "true":
                    driver_right[group] += 1
            if driver_ok != "true":
                if driver_ok == "none":
                    cause = "not reached (placed elsewhere)"
                elif waited:
                    cause = "a class the walk chose"
                elif past_open:
                    cause = "read past an open part"
                else:
                    cause = "other"
                driver_causes[(group, kind, cause, "index also" if not index_ok else "index right")] += 1
        elif tag == "D":
            driver_events += int(words[2])
        elif tag == "I":
            index_events += int(words[2])

print("questions", sum(questions.values()), dict(questions))
print("1. driver and index differ", sum(differ.values()), dict(differ),
      "; driver did not stand there", sum(unanswered.values()), dict(unanswered))
print("answers checked by the final count", checked)
print("2. index parted from the final count", dict(index_parted),
      "; the driver too", dict(both_parted), "; the driver right there", dict(driver_right))
print("3. driver parted from the final count", sum(driver_causes.values()))
for key, count in sorted(driver_causes.items(), key=lambda item: -item[1]):
    print("  ", count, *key)
print("4. events read: driver", driver_events, "index", index_events)
