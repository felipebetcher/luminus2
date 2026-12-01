"""Read the output of a run of `rewrite=reduce-tuple every whole-failure`
into rows: each difference with the program, the statement, the code, and
the new errors of that statement (code, message, line).

usage: parse_run.py RUN_OUTPUT > rows.json"""
import json, os, re, sys

ROOT = os.path.realpath(os.path.join(os.path.dirname(__file__), '../../../..'))

def statement_names(path):
    lines = open(path).read().split('\n')
    names, current = [], 'a statement'
    for line in lines:
        if line and not line[0].isspace() and line[0] not in ')}]' and not line.startswith('//'):
            m = re.match(r'(?:#\[[^\]]*\]\s*)?(?:public\s+)?(?:external\s+)?([A-Za-z_][A-Za-z_0-9]*)', line)
            current = m.group(1) if m else current
        names.append(current)
    return names

def main():
    text = open(sys.argv[1]).read().split('\n')
    blocks, block = [], None
    for line in text:
        if line.startswith('FAILED '):
            block = {'head': line, 'lines': []}
            blocks.append(block)
        elif block is not None:
            if line and not line.startswith(' '):
                block = None
                continue
            block['lines'].append(line)
    rows = []
    for b in blocks:
        parts = b['head'].split()
        program = parts[1]
        differences, errors = [], []
        error = None
        for line in b['lines']:
            m = re.match(r'  `([^`]*)`: (LUS\d+) (is reported, and was not|was reported, and is not)', line)
            if m:
                differences.append({'statement': m.group(1), 'code': m.group(2),
                                    'difference': 'reported' if m.group(3).startswith('is') else 'no longer reported'})
                continue
            m = re.match(r'  `([^`]*)` (is not checked, and was|was not checked, and is)', line)
            if m:
                differences.append({'statement': m.group(1), 'code': None, 'difference': m.group(2)})
                continue
            m = re.match(r'  the (test|compiler) panicked: (.*)', line)
            if m:
                differences.append({'statement': None, 'code': 'PANIC', 'difference': m.group(2)})
                continue
            m = re.match(r'    (error|warning)\[(LUS\d+)\]: (.*)', line)
            if m:
                error = {'code': m.group(2), 'message': m.group(3)}
                errors.append(error)
                continue
            m = re.match(r'\s+--> (.*):(\d+):\d+', line)
            if m and error is not None and 'file' not in error:
                path, number = m.group(1), int(m.group(2))
                real = os.path.realpath(path)
                error['file'] = real.replace(os.path.realpath(ROOT) + '/', '')
                error['line'] = number
                try:
                    error['statement'] = statement_names(real)[number - 1]
                except Exception:
                    error['statement'] = None
        for d in differences:
            mine = [e for e in errors if e.get('statement') == d['statement'] and (d['code'] is None or e['code'] == d['code'])]
            d['program'] = program
            d['errors'] = mine or [e for e in errors if e.get('statement') == d['statement']]
            rows.append(d)
        if not differences:
            rows.append({'program': program, 'statement': None, 'code': None, 'difference': 'unparsed', 'errors': errors, 'raw': b['lines'][:5]})
    json.dump(rows, sys.stdout, indent=1)

main()
