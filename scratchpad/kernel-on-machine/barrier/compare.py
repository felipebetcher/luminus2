"""Compares two runs of samples.py: verdicts, falls, orders and cost."""
import json, re, sys, collections, statistics

def load(path):
    out = {}
    for line in open(path):
        r = json.loads(line)
        out[(r['program'], r['definition'])] = r
    return out

def engine_row(r):
    rows = [x for x in r['rows'] if x.get('order') == 'engine']
    return rows[0] if rows else None

def bucket(r):
    if r['ended'] != 'exit 0':
        return r['ended']
    row = engine_row(r)
    if row is None:
        return 'no line'
    c = row.get('core', '')
    if c == 'stands': return 'stands'
    if c.startswith('apart'): return 'counted apart'
    if 'FedBack(Hole' in c: return 'FedBack(Hole)'
    if 'FedBack(Fact' in c: return 'FedBack(Fact)'
    m = re.match(r'(\w+)', c)
    return m.group(1) if m else c

def core_counts(r, seed='None'):
    for line in r['counts']:
        if f'seed={seed} ' in line or (seed == 'None' and 'seed=None' in line):
            d = dict(kv.split('=', 1) for kv in line.split()[1:])
            return d
    return None

def orders(r):
    """Drawn orders whose lines differ from the engine's: the verdicts of
    the block's statements as a multiset, or terms the measure found apart."""
    by = collections.defaultdict(list)
    for row in r['rows']:
        by[row.get('order', '')].append(row.get('core', ''))
    bad = []
    for order, cores in by.items():
        if order.startswith('seed') and sorted(cores) != sorted(by.get('engine', [])):
            bad.append((order, cores[:2], by.get('engine', [])[:2]))
    for row in r['rows']:
        if row.get('order', '').startswith('seed') and row.get("engine's order", '-').startswith('differ'):
            bad.append((row['order'], 'terms', row["engine's order"][:80]))
    return bad

def main():
    base, tip = load(sys.argv[1]), load(sys.argv[2])
    print('verdicts, base -> tip:')
    moves = collections.Counter((bucket(base[k]), bucket(tip[k])) for k in base if k in tip)
    for (a, b), n in sorted(moves.items(), key=lambda kv: -kv[1]):
        print(f'  {n:4} {a} -> {b}')
    print('tip totals:', collections.Counter(bucket(tip[k]) for k in tip).most_common())
    print('falls (base stands, tip does not):')
    for k in base:
        if k in tip and bucket(base[k]) == 'stands' and bucket(tip[k]) != 'stands':
            print('  ', k, '->', (engine_row(tip[k]) or {}).get('core', tip[k]['ended'])[:100])
    for name, run in (('base', base), ('tip', tip)):
        d = [(k, orders(r)) for k, r in run.items() if orders(r)]
        drawn = sum(1 for r in run.values() for row in r['rows'] if row.get('order', '').startswith('seed'))
        print(f'{name}: drawn-order lines {drawn}, differing from the engine order {len(d)}')
        for k, o in d[:8]:
            print('    ', k, o[:2])
    ratios = collections.defaultdict(list)
    sums = collections.Counter()
    for k in base:
        if k not in tip or bucket(base[k]) != 'stands' or bucket(tip[k]) != 'stands':
            continue
        cb, ct = core_counts(base[k]), core_counts(tip[k])
        eb, et = engine_row(base[k]), engine_row(tip[k])
        if not (cb and ct and eb and et):
            continue
        for key, b, t in (('steps', int(cb['steps']), int(ct['steps'])),
                          ('barriers', int(cb['barriers']), int(ct['barriers'])),
                          ('barrier reads', int(cb['reads']), int(ct['reads'])),
                          ('held', int(eb['held']), int(et['held']))):
            sums[(key, 'base')] += b
            sums[(key, 'tip')] += t
            if b > 0:
                ratios[key].append(t / b)
    print('cost where both stand (tip / base):')
    for key in ('steps', 'barriers', 'barrier reads', 'held'):
        r = sorted(ratios[key])
        if not r:
            continue
        p90 = r[int(0.9 * (len(r) - 1))]
        print(f'  {key}: n {len(r)}, median {statistics.median(r):.2f}, p90 {p90:.2f}, max {max(r):.2f}, '
              f'total {sums[(key, "tip")] / max(1, sums[(key, "base")]):.3f} '
              f'({sums[(key, "base")]} -> {sums[(key, "tip")]})')

if __name__ == "__main__":
    main()
