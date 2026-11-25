"""Groups what fails in a run of samples.py by what its trace says."""
import json, re, sys, collections
sys.path.insert(0, __import__('os').path.dirname(__file__))
from compare import load, bucket, engine_row  # noqa

def cause(r):
    b = bucket(r)
    t = r['traces']
    if b == 'stands':
        return None
    row = engine_row(r) or {}
    core = row.get('core', '')
    if b == 'FedBack(Hole)':
        c = re.search(r'cause (.*)', core)
        moved = [x for x in t if 'barrier-trace fault' in x]
        return 'FedBack(Hole): ' + (c.group(1) if c else '') + (' | ' + moved[0][30:200] if moved else '')
    if any('written_through TooDeep' in x for x in t):
        return b + ': a frozen term written through holes that name each other (TooDeep)'
    apart = [x for x in t if 'barrier-trace apart ' in x]
    if apart:
        kinds = re.findall(r'(Scoped|Kind|Hole|Rebuilt|Bound|Proof)\(', apart[0])
        return b + ': the equation refuses two values ' + '/'.join(kinds[:2])
    roots = [re.sub(r'\{.*', '', x.split('root ')[1]) for x in t if 'barrier-trace root' in x]
    return b + ': ' + core[:50] + (' root ' + ','.join(sorted(set(roots))) if roots else '')

if __name__ == '__main__':
    run = load(sys.argv[1])
    groups = collections.defaultdict(list)
    for k, r in run.items():
        c = cause(r)
        if c:
            groups[c].append(k[1])
    for c, ks in sorted(groups.items(), key=lambda kv: -len(kv[1])):
        print(f'{len(ks):3} {c[:230]}\n      {", ".join(ks[:8])}')
