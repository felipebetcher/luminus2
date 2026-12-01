"""Classify the rows of a run by the new errors of their statement.

usage: classify.py ROWS_JSON [OVERRIDES] > classified.json
OVERRIDES: lines `program statement CAUSE` that decide a row by hand."""
import json, re, sys

def cause_of(row):
    errors = row['errors']
    codes = {e['code'] for e in errors}
    text = ' '.join(e['message'] for e in errors)
    if row['code'] == 'PANIC':
        return 'C-PANIC-SILENT'
    for e in errors:
        m = e['message']
        if e['code'] == 'LUS2024' and 'the type expected here, `(' in m:
            return 'T-MIX'
        if e['code'] == 'LUS2001' and 'a record is taken apart by its constructor' in m:
            return 'T-MIX'
        if e['code'] == 'LUS2001' and 'a tuple stands where no tuple type is expected' in m:
            return 'T-MIX'
        if e['code'] == 'LUS2001' and re.search(r'expected `\((?!\))', m) and 'found `_' in m:
            return 'T-MIX'
        if e['code'] == 'LUS2001' and re.search(r'found `\(', m) and 'expected `_' in m:
            return 'T-MIX'
        if e['code'] == 'LUS2025':
            return 'T-OWN-TYPE'
        if e['code'] in ('LUS4025', 'LUS7001') and 'OfItsThreadStored' in m or 'a value of its thread is stored' in m:
            return 'T-THREAD-FIELD'
        if e['code'] == 'LUS1015':
            return 'T-ROLE-SHAPE'
        if e['code'] == 'LUS2024' and 'its constructors are .Reflexivity' in m:
            return 'T-EQUAL-ROW'
        if e['code'] == 'LUS2024' and 'the type expected here, `Equal(' in m:
            return 'T-EQUAL-ROW'
        if e['code'] == 'LUS2024' and 'has no constructor to build its value with' in m:
            return 'T-MIX'
        if e['code'] == 'LUS9003' and 'walked a part that no rule took' in m:
            return 'C-FAULT-PART'
    return None

def main():
    rows = json.load(open(sys.argv[1]))
    overrides = {}
    if len(sys.argv) > 2:
        for line in open(sys.argv[2]):
            line = line.split('#')[0].split()
            if len(line) >= 3:
                overrides[(line[0], line[1])] = line[2]
    for row in rows:
        key = (row['program'], row['statement'] or '-')
        cause = overrides.get(key) or cause_of(row) or overrides.get((row['program'], '*'))
        row['cause'] = 'T-MIX' if cause == 'MIX' else cause
    json.dump(rows, sys.stdout, indent=1)

main()
