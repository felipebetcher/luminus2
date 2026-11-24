#!/usr/bin/env python3
"""Sums the counts the prototype's instruments wrote, one file per process
(`LUMINUS_PROTOTYPE=DIRECTORY`, `luminus_structures::prototype`).

    python3 -I scratchpad/engine-prototype/counts.py DIRECTORY [EXAMPLES]

Prints each count summed over the processes, then up to EXAMPLES examples
of each kind (none by default), each with the block it was met in.
"""

import collections
import os
import sys


def main():
    directory = sys.argv[1]
    examples_kept = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    counts = collections.Counter()
    examples = collections.defaultdict(list)
    for name in sorted(os.listdir(directory)):
        with open(os.path.join(directory, name)) as lines:
            for line in lines:
                fields = line.rstrip("\n").split("\t")
                if fields[0] == "example":
                    examples[fields[1]].append(fields[2].split("/tests/")[-1])
                else:
                    counts[fields[0]] += int(fields[1])
    for key in sorted(counts):
        print(f"{counts[key]:>12}  {key}")
    for key in sorted(examples):
        seen = []
        for example in examples[key]:
            if example not in seen:
                seen.append(example)
        print(f"\n{key}: {len(seen)} kept")
        for example in seen[:examples_kept]:
            print(f"  {example[:400]}")


if __name__ == "__main__":
    main()
