"""The items of the checker that call each way of `Waited`, by the item
the call stands in. Run in `compiler`."""
import re, glob, collections
ways = ['keeping', 'passing_wait_up', 'none_where_made_since', 'answered_for_good',
        'read_again_by', 'answered_at', 'owed', 'answered_now']
items = collections.defaultdict(set)
for path in glob.glob('crates/luminus_checker*/src/**/*.rs', recursive=True):
    if path.endswith('waited.rs'): continue
    lines = open(path).read().split('\n')
    item = None
    for n, line in enumerate(lines):
        m = re.match(r'\s*(pub(\([^)]*\))? )?fn (\w+)', line)
        if m: item = m.group(3)
        for way in ways:
            if re.search(r'[.:]' + way + r'\(', line) and not line.strip().startswith('//'):
                items[way].add(f'{path[7:]}:{item}')
for way in ways:
    print(way, len(items[way]))
    for i in sorted(items[way]): print('   ', i)
