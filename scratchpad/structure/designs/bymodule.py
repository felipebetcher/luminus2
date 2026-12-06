import pickle, collections, sys
items, edges, result = pickle.load(open('/tmp/luminus-design/knots.pickle', 'rb'))
for p in sys.argv[1:]:
    pk, above, below, beside = result[p]
    rows = collections.defaultdict(lambda: [0, 0, 0, 0])
    for group, index in ((pk, 0), (above, 1), (below, 2), (beside, 3)):
        for k in group:
            if k in above and k in below and index == 2: continue
            file = k.split(':')[0].split('/src/')[-1]
            rows[file][index] += 1
    print(f"== {p}: file  knot/above/below/beside")
    for file, r in sorted(rows.items(), key=lambda x: -sum(x[1])):
        print(f"  {file:32} {r[0]:4} {r[1]:4} {r[2]:4} {r[3]:4}")
